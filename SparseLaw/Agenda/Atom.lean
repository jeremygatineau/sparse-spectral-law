module

public import ModelEdge
public import SparseLaw.Agenda.Integer
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # The zero atom is the limiting fraction of zero eigenvalues

Weak convergence alone allows that nonzero eigenvalues converge to zero. For the adjacency matrix this does not happen.
It has d n edges in the mean, so by `small_roots` at most a fraction O(1/|log r|) of the eigenvalues satisfies
0 < |λ| ≤ r. Hence the fraction of zero eigenvalues, with algebraic multiplicity, converges in probability to the mass of
the point zero (`zeros_tendsto`). -/
noncomputable section
open MeasureTheory Filter Topology Finset Polynomial
open SpectralEdge SpectralEdge.ModelEdge
namespace SparseLaw.Agenda

variable {d : ℝ} {n : ℕ} {μ : Measure ℂ} [IsProbabilityMeasure μ]

/-- The number of zero eigenvalues, with algebraic multiplicity. -/
def zeros (ω : Bernoulli.Ω n) : ℕ := #{i | eig ω i = 0}

/-- The number of edges, loops included. -/
def edges (ω : Bernoulli.Ω n) : ℕ := #{p | ω p = true}

lemma mean_edges (hd : 0 ≤ d) (n : ℕ) : ∫ ω, (edges ω : ℝ) ∂Bernoulli.law d n ≤ n * d := by
  have e (ω : Bernoulli.Ω n) : (edges ω : ℝ) = ∑ p, ({ω | ω p = true} : Set (Bernoulli.Ω n)).indicator 1 ω := by
    simp [edges, Finset.sum_boole, Set.indicator_apply]
  have p (q : Fin n × Fin n) : (Bernoulli.law d n).real {ω | ω q = true} = Bernoulli.prob d n := by
    rw [show {ω : Bernoulli.Ω n | ω q = true} = (fun ω => ω q) ⁻¹' {true} from rfl,
      ← map_measureReal_apply (measurable_pi_apply q) (measurableSet_singleton true), Bernoulli.marginal, measureReal_def,
      Bernoulli.bit_true, ENNReal.toReal_ofReal (Bernoulli.prob_nonneg d n)]
  simp only [e]
  rw [integral_finsetSum _ fun _ _ => .of_finite]
  simp only [integral_indicator_one (Set.to_countable _).measurableSet, p, sum_const, card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have : Bernoulli.prob d n ≤ d/n := max_le (by positivity) (min_le_right _ _)
  calc _ ≤ ((n * n : ℕ) : ℝ) * (d/n) := by gcongr
    _ = n * d := by push_cast; field_simp

/-- Few eigenvalues are small but not zero. -/
lemma small_le (ω : Bernoulli.Ω n) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) :
    |Real.log r| * #{i | eig ω i ≠ 0 ∧ ‖eig ω i‖ ≤ r} ≤ edges ω := by
  let M : Matrix (Fin n) (Fin n) ℤ := fun i j => if ω (i, j) then 1 else 0
  have eM : M.map (Int.castRingHom ℂ) = Bernoulli.matrix ω := by
    ext i j; rw [Matrix.map_apply]; by_cases h : ω (i, j) <;> simp [M, Bernoulli.matrix, h]
  have h := small_roots M r0 r1
  have c : ((Bernoulli.matrix ω).charpoly.roots.filter fun a => a ≠ 0 ∧ ‖a‖ ≤ r).card =
      #{i | eig ω i ≠ 0 ∧ ‖eig ω i‖ ≤ r} := by
    rw [← Eigenlists.spectrum_multiset, Multiset.filter_map, Multiset.card_map]; rfl
  have s : ∑ i, ∑ j, |(M i j : ℝ)| = edges ω := by
    rw [← Fintype.sum_prod_type' fun i j => |(M i j : ℝ)|, edges, ← Finset.sum_boole]
    exact sum_congr rfl fun p _ => by by_cases h : ω p <;> simp [M, h]
  rwa [eM, c, s] at h

/-- The test function that is one at zero and vanishes outside the disk of radius r. -/
private def bump (r : ℝ) (z : ℂ) : ℝ := max 0 (1 - r⁻¹ * ‖z‖)

private lemma bump_bounds {r : ℝ} (r0 : 0 < r) (z : ℂ) : 0 ≤ bump r z ∧ bump r z ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩

private lemma bump_average (ω : Bernoulli.Ω n) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) :
    |average (bump r) ω - (zeros ω : ℝ)/n| ≤ edges ω/(n * |Real.log r|) := by
  have L : 0 < |Real.log r| := abs_pos.2 (Real.log_neg r0 r1).ne
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [ModelEdge.average]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have lo : (zeros ω : ℝ) ≤ ∑ i, bump r (eig ω i) := by
    rw [zeros, ← Finset.sum_boole]
    refine sum_le_sum fun i _ => ?_
    split_ifs with h
    · simp [bump, h]
    · exact (bump_bounds r0 _).1
  have hi : ∑ i, bump r (eig ω i) ≤ zeros ω + (#{i | eig ω i ≠ 0 ∧ ‖eig ω i‖ ≤ r} : ℝ) := by
    rw [zeros, ← Finset.sum_boole, ← Finset.sum_boole, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases h : eig ω i = 0
    · simpa [h] using (bump_bounds r0 0).2
    by_cases h' : ‖eig ω i‖ ≤ r
    · simpa [h, h'] using (bump_bounds r0 _).2
    · have : 1 ≤ r⁻¹ * ‖eig ω i‖ := by rw [inv_mul_eq_div, one_le_div r0]; exact (not_le.1 h').le
      simp [h, h', bump, this]
  have s := small_le ω r0 r1
  rw [ModelEdge.average, ← sub_div, abs_div, abs_of_pos hn', abs_of_nonneg (by linarith), mul_comm (n:ℝ), ← div_div]
  gcongr
  rw [le_div_iff₀ L]
  nlinarith

/-- **The fraction of zero eigenvalues converges to the mass of the point zero**, in probability. -/
theorem zeros_tendsto (hd : 0 ≤ d) (hw : Weak d μ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (Bernoulli.law d n).real {ω | δ < |(zeros ω : ℝ)/n - μ.real {0}|}) atTop (𝓝 0) := by
  have r0 : Tendsto (fun k : ℕ => ((k:ℝ)+2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have rpos (k : ℕ) : 0 < ((k:ℝ)+2)⁻¹ := by positivity
  have rlt (k : ℕ) : ((k:ℝ)+2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [k.cast_nonneg (α := ℝ)])
  have test : Tendsto (fun k : ℕ => ∫ z, bump ((k:ℝ)+2)⁻¹ z ∂μ) atTop (𝓝 (μ.real {0})) := by
    rw [← integral_indicator_one (measurableSet_singleton (0:ℂ))]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun k => (by unfold bump; fun_prop : Continuous (bump _)).aestronglyMeasurable) (integrable_const _)
      (fun k => .of_forall fun z => ?_) (.of_forall fun z => ?_)
    · rw [Real.norm_of_nonneg (bump_bounds (rpos k) z).1]; exact (bump_bounds (rpos k) z).2
    · refine tendsto_const_nhds.congr' ?_
      by_cases hz : z = 0
      · simp [bump, hz]
      filter_upwards [r0.eventually_lt_const (norm_pos_iff.2 hz)] with k hk
      have : 1 ≤ ((k:ℝ)+2) * ‖z‖ := ((inv_lt_iff_one_lt_mul₀' (by positivity)).1 hk).le
      simp [bump, hz, this]
  have logs : Tendsto (fun k : ℕ => 3*d/δ/|Real.log ((k:ℝ)+2)⁻¹|) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    simp only [Real.log_inv, abs_neg]
    exact tendsto_abs_atTop_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le measureReal_nonneg, fun ε hε => ?_⟩
  obtain ⟨k, close, small⟩ := ((Metric.tendsto_nhds.1 test (δ/3) (by positivity)).and
    (logs.eventually_lt_const (half_pos hε))).exists
  set r := ((k:ℝ)+2)⁻¹
  have L : 0 < |Real.log r| := abs_pos.2 (Real.log_neg (rpos k) (rlt k)).ne
  have weak := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (hw (bump r) (by unfold bump; fun_prop) (bump_bounds (rpos k)) (δ/3) (by positivity))
  filter_upwards [weak.eventually_lt_const (half_pos hε), eventually_gt_atTop 0] with n h hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have markov : (Bernoulli.law d n).real {ω | δ/3 * (n * |Real.log r|) ≤ edges ω} ≤ 3*d/δ/|Real.log r| := by
    have := mul_meas_ge_le_integral_of_nonneg (μ := Bernoulli.law d n) (f := fun ω => (edges ω : ℝ))
      (.of_forall fun _ => Nat.cast_nonneg _) .of_finite (δ/3 * (n * |Real.log r|))
    have := this.trans (mean_edges hd n)
    rw [div_div, le_div_iff₀ (by positivity)]
    calc _ = 3/n * (δ/3 * (n * |Real.log r|) *
          (Bernoulli.law d n).real {ω | δ/3 * (n * |Real.log r|) ≤ edges ω}) := by field_simp
      _ ≤ 3/n * (n * d) := by gcongr
      _ = 3*d := by field_simp
  have sub : {ω : Bernoulli.Ω n | δ < |(zeros ω : ℝ)/n - μ.real {0}|} ⊆
      {ω | δ/3 < |average (bump r) ω - ∫ z, bump r z ∂μ|} ∪ {ω | δ/3 * (n * |Real.log r|) ≤ edges ω} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hc hω
    have a := bump_average ω (rpos k) (rlt k)
    have b : (edges ω : ℝ)/(n * |Real.log r|) < δ/3 := by rw [div_lt_iff₀ (by positivity)]; exact hc.2
    rw [Real.dist_eq] at close
    have t1 := abs_sub_le ((zeros ω : ℝ)/n) (average (bump r) ω) (μ.real {0})
    have t2 := abs_sub_le (average (bump r) ω) (∫ z, bump r z ∂μ) (μ.real {0})
    rw [abs_sub_comm] at a
    linarith [hc.1]
  have h : (Bernoulli.law d n).real {ω | δ/3 < |average (bump r) ω - ∫ z, bump r z ∂μ|} < ε/2 := h
  have u := (measureReal_mono (μ := Bernoulli.law d n) sub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  linarith

end SparseLaw.Agenda
