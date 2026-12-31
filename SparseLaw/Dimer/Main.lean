module

public import BernDegree
public import WindowLaw
public import SparseLaw.Agenda.CyclePacking
public import SparseLaw.Dimer.Limit
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # The cycle packing number and the zero atom

Let L_n be the largest number of vertices of the random graph covered by disjoint directed cycles, and μ the
limiting eigenvalue law for mean degree d > 1. Then L_n/n → 1 - μ({0}) in probability (`packing_limit`).

The lower bound holds since at most L_n eigenvalues are nonzero (`Agenda.packing_lower`). For the upper
bound take the mean of the inequality for the monomer-dimer sum (`packing_diag_le`). As n → ∞ the mean number
of matched pairs (i,i) divided by n converges to the regularized radial distribution function, and as η → 0
this converges to F(r) = μ(|z| ≤ r). So for q = r², p = R² and Q > 0 (`mean_packing_radius`)

  log(1/r²) lim sup E L_n/n ≤ log(R²/r²) (1 - F(r)) + log(Q/R²) (1 - F(R)) + d/Q.

For R = r → 0 and Q = 1 the right side divided by log(1/r²) tends to 1 - μ({0}) (`mean_packing_le`). So the
mean of L_n/n is asymptotically at most the lower bound, and L_n/n concentrates (`packing_upper`). For r < 1,
R ↓ √d and Q → ∞ the same inequality bounds the mass outside the origin by the distribution function,

  (1 - μ({0})) log(1/r²) ≤ log(d/r²) (1 - F(r)) (`atom_le`). -/
open MeasureTheory Filter Topology
open SpectralEdge SpectralEdge.ModelEdge SpectralEdge.TreeSpace
open SparseLaw.Agenda (Edge packing packing_lower packing_tendsto)
noncomputable section
namespace SparseLaw.Dimer

variable {d r R Q η : ℝ} {n : ℕ} {μ : Measure ℂ} [IsProbabilityMeasure μ]

/-- The mean number of edges is at most d n. -/
private lemma mean_edges (hd : 0 ≤ d) (n : ℕ) :
    ∫ ω, ∑ i, ∑ j, adj ω false i j ∂Bernoulli.law d n ≤ n*d := by
  have one (i j : Fin n) : ∫ ω, adj ω false i j ∂Bernoulli.law d n = Bernoulli.prob d n := by
    have e : (fun ω : Bernoulli.Ω n => adj ω false i j) =
        ({ω | ω (i,j) = true} : Set (Bernoulli.Ω n)).indicator fun _ => 1 := by
      funext ω; simp [adj, Set.indicator]
    have m := Measure.map_apply (μ := Bernoulli.law d n) (measurable_pi_apply (i,j))
        (measurableSet_singleton true)
    rw [Bernoulli.marginal, Bernoulli.bit_true] at m
    rw [e, integral_indicator_const _ (Set.to_countable _).measurableSet, smul_eq_mul, mul_one,
        measureReal_def]
    exact (congrArg ENNReal.toReal m.symm).trans (ENNReal.toReal_ofReal (Bernoulli.prob_nonneg d n))
  simp_rw [integral_finsetSum _ fun _ _ => Integrable.of_finite, one]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (RandomCharpoly.np_le hd n) (Nat.cast_nonneg n)

/-- The inequality for the mean of the packing number at finite n. -/
private lemma mean_packing_finite (hd : 0 ≤ d) (hr : 0 < r) (hR : 0 < R) (hQ : 0 < Q) (he : 0 < η)
    (hn : 0 < n) :
    -Real.log (r^2) * ∫ ω, (packing (Edge ω) : ℝ)/n ∂Bernoulli.law d n ≤
      Real.log (R^2/r^2) * (1 - ∫ ω, (∑ i, diag (adj ω false) (r^2) η i)/n ∂Bernoulli.law d n) +
        Real.log (Q/R^2) * (1 - ∫ ω, (∑ i, diag (adj ω false) (R^2) η i)/n ∂Bernoulli.law d n) +
            (η^2 + d)/Q := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have point (ω : Bernoulli.Ω n) : -Real.log (r^2) * ((packing (Edge ω) : ℝ)/n) ≤
      Real.log (R^2/r^2) * (1 - (∑ i, diag (adj ω false) (r^2) η i)/n) +
        Real.log (Q/R^2) * (1 - (∑ i, diag (adj ω false) (R^2) η i)/n) +
            (η^2 + (∑ i, ∑ j, adj ω false i j)/n)/Q := by
    have h := packing_diag_le (E := Edge ω) (p := R^2) (adj_nonneg ω false)
      (fun i j h => by
        simp only [adj, Bool.false_eq_true, ite_false]
        rw [ite_eq_left (show ω (i,j) = true from h)]) (by positivity : 0 < r^2) (by positivity) hQ he
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)] at h ⊢
    refine le_of_mul_le_mul_left ?_ hn'
    field_simp at h ⊢
    linarith
  have m := integral_mono (μ := Bernoulli.law d n) Integrable.of_finite Integrable.of_finite point
  have f (g : Bernoulli.Ω n → ℝ) : Integrable g (Bernoulli.law d n) := .of_finite
  rw [integral_const_mul, integral_add (f _) (f _), integral_add (f _) (f _), integral_const_mul,
      integral_const_mul,
    integral_sub (f _) (f _), integral_sub (f _) (f _), integral_div Q, integral_add (f _) (f _),
    integral_div (n:ℝ) (fun ω : Bernoulli.Ω n => ∑ i, ∑ j, adj ω false i j)] at m
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at m
  refine m.trans ?_
  gcongr
  rw [div_le_iff₀ hn', mul_comm]
  exact mean_edges hd n

/-- **The mean of L_n/n and the radial distribution function.** -/
theorem mean_packing_radius (hd : 1 < d) (hw : Weak d μ) (hr : 0 < r) (hR : 0 < R) (hQ : 0 < Q)
    (cr : ContinuousAt (Radial.cdf μ) r) (cR : ContinuousAt (Radial.cdf μ) R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, -Real.log (r^2) * ∫ ω, (packing (Edge ω) : ℝ)/n ∂Bernoulli.law d n ≤
      Real.log (R^2/r^2) * (1 - Radial.cdf μ r) + Real.log (Q/R^2) * (1 - Radial.cdf μ R) + d/Q + ε := by
  have reg {s : ℝ} (s0 : 0 < s) (c : ContinuousAt (Radial.cdf μ) s) :=
      Manuscript.radial_limit hd hw (Plant.small_log hd) s s0 c
  have lim : Tendsto (fun η => Real.log (R^2/r^2) * (1 - regular d r η) + Real.log (Q/R^2) *
      (1 - regular d R η) + (η^2 + d)/Q)
      (𝓝[>] 0) (𝓝 (Real.log (R^2/r^2) * (1 - Radial.cdf μ r) + Real.log (Q/R^2) * (1 - Radial.cdf μ R) +
          (0^2 + d)/Q)) :=
    ((((reg hr cr).const_sub 1).const_mul _).add (((reg hR cR).const_sub 1).const_mul _)).add
      ((((continuous_pow 2).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds).add_const d |>.div_const _)
  obtain ⟨η, h, he⟩ := ((lim.eventually_lt_const (lt_add_of_pos_right _ hε)).and self_mem_nhdsWithin).exists
  have he : 0 < η := he
  have fin := ((((mean_diag_tendsto hd hr he).const_sub 1).const_mul (Real.log (R^2/r^2))).add
    (((mean_diag_tendsto hd hR he).const_sub 1).const_mul (Real.log (Q/R^2)))).add_const ((η^2 + d)/Q)
  filter_upwards [fin.eventually_lt_const h, eventually_gt_atTop 0] with n hn n0
  refine ((mean_packing_finite (zero_lt_one.trans hd).le hr hR hQ he n0).trans hn.le).trans_eq ?_
  norm_num

/-- **The mean of L_n/n is asymptotically at most 1 - μ({0}).** -/
theorem mean_packing_le (hd : 1 < d) (hw : Weak d μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∫ ω, (packing (Edge ω) : ℝ)/n ∂Bernoulli.law d n ≤ 1 - μ.real {0} + ε := by
  -- a small radius r, at which the distribution function is continuous
  have small : Tendsto (fun r : ℝ => (d + 1)/(-Real.log (r^2))) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ?_))
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_pow 2).tendsto' (0:ℝ) 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr using pow_pos (Set.mem_Ioi.1 hr) 2
  obtain ⟨b, hb, B⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (small.eventually_lt_const hε)
  obtain ⟨r, ⟨r0, rb⟩, cont⟩ := Radial.regular_radius (μ := μ) (lt_min hb one_pos)
  have r1 := rb.trans_le (min_le_right _ _)
  have hr : (d + 1)/(-Real.log (r^2)) < ε := B ⟨r0, rb.trans_le (min_le_left _ _)⟩
  have hl : 0 < -Real.log (r^2) := neg_pos.2 (Real.log_neg (by positivity) (by nlinarith))
  have atom : μ.real {0} ≤ Radial.cdf μ r :=
    measureReal_mono (Set.singleton_subset_iff.2 (Metric.mem_closedBall_self r0.le))
  filter_upwards [mean_packing_radius hd hw r0 r0 one_pos cont cont one_pos] with n h
  rw [div_self (by positivity), Real.log_one, zero_mul, zero_add, one_div, Real.log_inv, div_one,
      add_assoc] at h
  rw [div_lt_iff₀ hl] at hr
  have := mul_le_mul_of_nonneg_left atom hl.le
  refine le_of_mul_le_mul_left ?_ hl
  linarith

/-- **The upper bound for the cycle packing number**, in probability. -/
theorem packing_upper (hd : 1 < d) (hw : Weak d μ) : ∀ δ > 0, Tendsto (fun n =>
    (Bernoulli.law d n).real {ω | 1 - μ.real {0} + δ < (packing (Edge ω) : ℝ)/n}) atTop (𝓝 0) := by
  intro δ hδ
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set a := 1 - μ.real {0}
  have a1 : a ≤ 1 := sub_le_self _ measureReal_nonneg
  set t := δ*ε/4 with ht
  have t0 : 0 < t := by positivity
  filter_upwards [mean_packing_le hd hw t0,
    (packing_lower (zero_lt_one.trans hd).le hw t0).eventually_lt_const t0] with n up low
  set H : Set (Bernoulli.Ω n) := {ω | a + δ < (packing (Edge ω) : ℝ)/n}
  set S : Set (Bernoulli.Ω n) := {ω | (packing (Edge ω) : ℝ)/n < a - t}
  -- the mean exceeds a - t by δ times the probability of the upper tail, up to the lower tail
  have point (ω : Bernoulli.Ω n) :
      a - t + δ * H.indicator (fun _ => 1) ω - S.indicator (fun _ => 1) ω ≤ (packing (Edge ω) : ℝ)/n := by
    have p : (0:ℝ) ≤ (packing (Edge ω) : ℝ)/n := by positivity
    by_cases h : ω ∈ H <;> by_cases s : ω ∈ S <;>
      simp only [h, s, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true] <;>
      simp only [H, S, Set.mem_ofPred_eq, not_lt] at h s <;> linarith
  have m := integral_mono (μ := Bernoulli.law d n) Integrable.of_finite Integrable.of_finite point
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,
    integral_const_mul, integral_indicator_const _ (Set.to_countable _).measurableSet,
    integral_indicator_const _ (Set.to_countable _).measurableSet] at m
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one] at m
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have low : (Bernoulli.law d n).real S < t := low
  have key : δ * (Bernoulli.law d n).real H < δ * ε := by
    have : δ * (Bernoulli.law d n).real H ≤ 3*t := by linarith
    refine this.trans_lt ?_
    rw [ht]
    linarith [mul_pos hδ hε]
  exact lt_of_mul_lt_mul_left key hδ.le

/-- **The cycle packing number.** For d > 1 the largest number of vertices covered by disjoint directed cycles, divided by n,
converges to 1 - μ({0}) in probability. -/
theorem packing_limit (hd : 1 < d) (hw : Weak d μ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (Bernoulli.law d n).real {ω | δ < |(packing (Edge ω) : ℝ)/n -
        (1 - μ.real {0})|}) atTop (𝓝 0) :=
  packing_tendsto (zero_lt_one.trans hd).le hw (packing_upper hd hw) hδ

/-- There is no mass outside the disk of radius √d. -/
private lemma cdf_one (hd : 1 < d) (hw : Weak d μ) {R : ℝ} (hR : √d < R) : Radial.cdf μ R = 1 := by
  have K (n : ℕ) : μ (Metric.closedBall 0 n ∩ {z | R ≤ ‖z‖}) = 0 := by
    by_contra h
    obtain ⟨w, hK, hs⟩ := Radial.compact_has_support ((isCompact_closedBall (0:ℂ) n).inter_right
      (isClosed_le continuous_const continuous_norm)) h
    exact absurd (ModelEdge.outer hw (ModelEdge.actual_upper hd) w hs) (hR.trans_le hK.2).not_ge
  have null : μ (Metric.closedBall (0:ℂ) R)ᶜ = 0 := by
    refine measure_mono_null (fun z hz => ?_) (measure_iUnion_null K)
    obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
    have hz : ¬ z ∈ Metric.closedBall (0:ℂ) R := hz
    rw [mem_closedBall_zero_iff, not_le] at hz
    exact Set.mem_iUnion.2 ⟨n, mem_closedBall_zero_iff.2 hn, hz.le⟩
  have c := probReal_compl_eq_one_sub (μ := μ)
      (s := Metric.closedBall (0:ℂ) R) Metric.isClosed_closedBall.measurableSet
  rw [measureReal_def, null, ENNReal.toReal_zero] at c
  change μ.real (Metric.closedBall 0 R) = 1
  linarith

/-- **The atom and the radial distribution function.** The mass outside the origin is not much larger than
the mass outside a disk of radius r < 1. -/
theorem atom_le (hd : 1 < d) (hw : Weak d μ) (hr : 0 < r) (h1 : r < 1) :
    -Real.log (r^2) * (1 - μ.real {0}) ≤ Real.log (d/r^2) * (1 - Radial.cdf μ r) := by
  have d0 := zero_lt_one.trans hd
  set a := 1 - μ.real {0}
  have neg {s : ℝ} (s0 : 0 < s) (s1 : s < 1) : 0 < -Real.log (s^2) :=
    neg_pos.2 (Real.log_neg (by positivity) (by nlinarith))
  -- the mean of L_n/n is asymptotically at least a
  have low {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, a - ε ≤ ∫ ω,
      (packing (Edge ω) : ℝ)/n ∂Bernoulli.law d n := by
    have a1 : a ≤ 1 := sub_le_self _ measureReal_nonneg
    filter_upwards [(packing_lower d0.le hw (half_pos hε)).eventually_lt_const (half_pos hε)] with n h
    set S : Set (Bernoulli.Ω n) := {ω | (packing (Edge ω) : ℝ)/n < a - ε/2}
    have point (ω : Bernoulli.Ω n) : a - ε/2 - S.indicator (fun _ => 1) ω ≤ (packing (Edge ω) : ℝ)/n := by
      have p : (0:ℝ) ≤ (packing (Edge ω) : ℝ)/n := by positivity
      by_cases s : ω ∈ S
      · rw [Set.indicator_of_mem s]; linarith
      · rw [Set.indicator_of_notMem s]
        have s : ¬ (packing (Edge ω) : ℝ)/n < a - ε/2 := s
        linarith [not_lt.1 s]
    have m := integral_mono (μ := Bernoulli.law d n) Integrable.of_finite Integrable.of_finite point
    rw [integral_sub Integrable.of_finite Integrable.of_finite,
      integral_indicator_const _ (Set.to_countable _).measurableSet] at m
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one] at m
    have h : (Bernoulli.law d n).real S < ε/2 := h
    linarith
  have two {s R Q : ℝ} (s0 : 0 < s) (s1 : s < 1) (R0 : 0 < R) (Q0 : 0 < Q)
      (cs : ContinuousAt (Radial.cdf μ) s)
      (cR : ContinuousAt (Radial.cdf μ) R) (one : Radial.cdf μ R = 1) :
      -Real.log (s^2) * a ≤ Real.log (R^2/s^2) * (1 - Radial.cdf μ s) + d/Q := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have l := neg s0 s1
    obtain ⟨n, h, h'⟩ := ((mean_packing_radius hd hw s0 R0 Q0 cs cR (half_pos hε)).and
      (low (div_pos (half_pos hε) l))).exists
    have := mul_le_mul_of_nonneg_left h' l.le
    rw [mul_sub, mul_div_cancel₀ _ l.ne'] at this
    rw [one, sub_self, mul_zero, add_zero] at h
    linarith
  -- continuity points close to r and to the edge
  have rt (k : ℕ) : r < r + (1-r)/((k:ℝ)+1) := lt_add_of_pos_right _ (div_pos (by linarith) (by positivity))
  have Rt (k : ℕ) : √d < √d + 1/((k:ℝ)+1) := lt_add_of_pos_right _ (by positivity)
  choose s hs cs using fun k => Radial.regular_radius (μ := μ) (rt k)
  choose R hR cR using fun k => Radial.regular_radius (μ := μ) (Rt k)
  have ls : Tendsto s atTop (𝓝 r) := by
    have l : Tendsto (fun k : ℕ => r + (1-r)/((k:ℝ)+1)) atTop (𝓝 (r + 0)) :=
      (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).const_add r
    rw [add_zero] at l
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l (fun k => (hs k).1.le) fun k =>
        (hs k).2.le
  have lR : Tendsto R atTop (𝓝 √d) := by
    have l := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add √d
    rw [add_zero] at l
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l (fun k => (hR k).1.le) fun k =>
        (hR k).2.le
  have key k : -Real.log (s k^2) * a ≤ Real.log (R k^2/s k^2) * (1 - Radial.cdf μ r) := by
    have s0 := hr.trans (hs k).1
    have s1 : s k < 1 := by
      have : (1-r)/((k:ℝ)+1) ≤ 1-r := div_le_self (by linarith) (by linarith [k.cast_nonneg (α := ℝ)])
      linarith [(hs k).2]
    have q1 : 1 < √d := Real.lt_sqrt_of_sq_lt (by linarith)
    have R1 : 1 < R k := q1.trans (hR k).1
    have R0 : 0 < R k := one_pos.trans R1
    have one := cdf_one hd hw (hR k).1
    have up : -Real.log (s k^2) * a ≤ Real.log (R k^2/s k^2) * (1 - Radial.cdf μ (s k)) := by
      have l : Tendsto (fun Q : ℝ => Real.log (R k^2/s k^2) * (1 - Radial.cdf μ (s k)) + d/Q) atTop
          (𝓝 (Real.log (R k^2/s k^2) * (1 - Radial.cdf μ (s k)) + 0)) :=
        (tendsto_const_nhds.div_atTop tendsto_id).const_add _
      rw [add_zero] at l
      exact ge_of_tendsto l ((eventually_gt_atTop 0).mono fun Q hQ => two s0 s1 R0 hQ (cs k) (cR k) one)
    refine up.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) (Real.log_nonneg ?_))
    · exact measureReal_mono (Metric.closedBall_subset_closedBall (hs k).1.le)
    · rw [one_le_div (by positivity)]
      exact pow_le_pow_left₀ s0.le (s1.trans R1).le 2
  have l1 : Tendsto (fun k => -Real.log (s k^2) * a) atTop (𝓝 (-Real.log (r^2) * a)) :=
    (((ls.pow 2).log (by positivity)).neg).mul_const a
  have l2 : Tendsto (fun k => Real.log (R k^2/s k^2) * (1 - Radial.cdf μ r)) atTop
      (𝓝 (Real.log (√d^2/r^2) * (1 - Radial.cdf μ r))) :=
    (((lR.pow 2).div (ls.pow 2) (by positivity)).log (by positivity)).mul_const _
  rw [Real.sq_sqrt d0.le] at l2
  exact le_of_tendsto_of_tendsto' l1 l2 key

end SparseLaw.Dimer
