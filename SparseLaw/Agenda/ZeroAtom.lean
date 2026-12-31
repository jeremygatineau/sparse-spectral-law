module

public import SparseLaw.Agenda.CyclePacking
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The lower bound for the zero atom

Let s be the positive solution of s = 1 - exp(-d s). The mean of L_n/n, the fraction of vertices covered by a largest
cycle packing, is asymptotically at most s² - (d²/2) e^(-3d) s³ (`packing_upper`). Hence
μ({0}) ≥ 1 - s² + (d²/2) e^(-3d) s³ (`zero_atom_gain`), and in particular μ({0}) > 1 - s² (`zero_atom_strict`).

The term with s³ comes from two vertices with the same single successor. They cannot both lie in a packing. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
open SpectralEdge SpectralEdge.TreeSpace
namespace SparseLaw.Agenda

variable {d s : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]

/-- Forks have a positive probability in the limit. -/
lemma twin_prob (hd : 0 < d) (hs : s = 1 - Real.exp (-(d*s))) (s0 : 0 < s) (k : ℕ) :
    s * (poissonWeight d.toNNReal 2 * (Real.exp (-d) * s)^2) ≤ (law d).real {τ | Twin τ k} := by
  let G : Set Ω := {τ | τ ([], false) = 0} ∩ {τ | Side τ true k}
  have mz : MeasurableSet {z : ℕ × (ℕ → Ω) | z.1 = 0} := measurable_fst (measurableSet_singleton 0)
  have mG : MeasurableSet G := ((measurable_pi_apply _) (measurableSet_singleton 0)).inter (side_measurable _ _)
  have root : (law d).real {τ | τ ([], false) = 0} = Real.exp (-d) := by
    simpa using! count_law hd.le false 0
  have sv := le_survival hd.le hs (k+1)
  have pG : (law d).real G = Real.exp (-d) * survival d (k+1) := by
    have h := (sides_independent d).measure_inter_preimage_eq_mul _ _ mz (dead_meas k).compl
    have e : side true ⁻¹' (dead k)ᶜ = {τ | Side τ true k} := Set.ext fun τ => (side_iff τ true).symm
    have f : side false ⁻¹' {z : ℕ × (ℕ → Ω) | z.1 = 0} = {τ | τ ([], false) = 0} := rfl
    rw [e, f] at h
    rw [measureReal_def, h, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, root, side_prob hd.le,
      ← survival_succ hd.le]
  let F : Set (ℕ → Ω) := Set.pi (({0, 1} : Finset ℕ) : Set ℕ) fun _ => G
  have mF : MeasurableSet F := .pi (Finset.countable_toSet _) fun _ _ => mG
  have two : (law d).real (side true ⁻¹' ({2} ×ˢ F)) = poissonWeight d.toNNReal 2 * (law d).real G ^ 2 := by
    rw [← map_measureReal_apply (side_meas true) ((measurableSet_singleton 2).prod mF), side_map, measureReal_def,
      Measure.prod_prod, Measure.infinitePi_pi _ fun _ _ => mG, poissonMeasure_singleton_eq]
    simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal poissonWeight_nonneg, measureReal_def]
  have ind := (sides_independent d).measure_inter_preimage_eq_mul _ _ (dead_meas k).compl
    ((measurableSet_singleton 2).prod mF)
  have sub : side false ⁻¹' (dead k)ᶜ ∩ side true ⁻¹' ({2} ×ˢ F) ⊆ {τ | Twin τ k} := by
    rintro τ ⟨a, b, c⟩
    have b : τ ([], true) = 2 := b
    have c0 : branch (true, 0) τ ∈ G := c 0 (by simp)
    have c1 : branch (true, 1) τ ∈ G := c 1 (by simp)
    exact ⟨(side_iff τ false).2 a, 0, by omega, 1, by omega, by decide, ⟨c0.1, (alive_branch τ _ _).2 c0.2⟩,
      c1.1, (alive_branch τ _ _).2 c1.2⟩
  have left : (law d).real (side false ⁻¹' (dead k)ᶜ) = survival d (k+1) := by
    rw [show side false ⁻¹' (dead k)ᶜ = {τ | Side τ false k} from Set.ext fun τ => (side_iff τ false).symm,
      side_prob hd.le, ← survival_succ hd.le]
  refine le_trans ?_ (measureReal_mono sub)
  rw [measureReal_def, ind, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, left, two, pG]
  have := poissonWeight_nonneg (d := d.toNNReal) (n := 2)
  have := s0.le.trans sv
  gcongr

/-- The gain from the forks. -/
private lemma gain_pos (hd : 0 < d) (s0 : 0 < s) : 0 < s * (poissonWeight d.toNNReal 2 * (Real.exp (-d) * s)^2) := by
  have : 0 < poissonWeight d.toNNReal 2 := by
    have : 0 < (d.toNNReal : ℝ) := by rwa [Real.coe_toNNReal d hd.le]
    unfold poissonWeight; positivity
  positivity

/-- Every number below 1 - s² + gain is a lower bound for the fraction of the vertices that a packing misses. -/
private lemma eventually_lost (hd : 1 < d) (s0 : 0 < s) (hs : s = 1 - Real.exp (-(d*s))) {c : ℝ}
    (hc : c < 1 - s^2 + s * (poissonWeight d.toNNReal 2 * (Real.exp (-d) * s)^2)) :
    ∀ᶠ n in atTop, c ≤ 1 - (∫ ω, (packing (Edge ω) : ℝ) ∂Bernoulli.law d n)/n := by
  have hd0 := zero_lt_one.trans hd
  have lim := ((((survival_tendsto hd0 s0 hs).comp (tendsto_add_atTop_nat 1)).pow 2).const_sub 1).add_const
    (s * (poissonWeight d.toNNReal 2 * (Real.exp (-d) * s)^2))
  obtain ⟨k, hk⟩ := (lim.eventually_const_lt hc).exists
  refine mean_lower hd k (hk.trans_le ?_)
  rw [lost_prob hd0.le]
  exact add_le_add_right (twin_prob hd0 hs s0 k) _

/-- **A cycle packing covers less than the fraction s² of the vertices**, in the mean and in the limit. -/
theorem packing_upper (hd : 1 < d) (s0 : 0 < s) (hs : s = 1 - Real.exp (-(d*s))) {c : ℝ}
    (hc : s^2 - s * (poissonWeight d.toNNReal 2 * (Real.exp (-d) * s)^2) < c) :
    ∀ᶠ n in atTop, (∫ ω, (packing (Edge ω) : ℝ) ∂Bernoulli.law d n)/n ≤ c :=
  (eventually_lost hd s0 hs (c := 1-c) (by linarith)).mono fun n h => by linarith

/-- **The lower bound for the zero atom**, with the contribution of the forks. -/
theorem zero_atom_gain (hd : 1 < d) (hw : ModelEdge.Weak d μ) (s0 : 0 < s) (hs : s = 1 - Real.exp (-(d*s))) :
    1 - s^2 + s * (poissonWeight d.toNNReal 2 * (Real.exp (-d) * s)^2) ≤ μ.real {0} := by
  refine le_of_forall_lt_imp_le_of_dense fun c h2 => ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have dev := (zeros_tendsto (zero_lt_one.trans hd).le hw (half_pos hε)).eventually_lt_const (half_pos hε)
  obtain ⟨n, low, dev, hn⟩ := ((eventually_lost hd s0 hs h2).and (dev.and (eventually_gt_atTop 0))).exists
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set P := Bernoulli.law d n
  let B : Set (Bernoulli.Ω n) := {ω | ε/2 < |(zeros ω : ℝ)/n - μ.real {0}|}
  have mB : MeasurableSet B := (Set.to_countable _).measurableSet
  have point (ω : Bernoulli.Ω n) : 1 - (packing (Edge ω) : ℝ)/n ≤ μ.real {0} + ε/2 + B.indicator 1 ω := by
    have z : (n:ℝ) ≤ zeros ω + packing (Edge ω) := by exact_mod_cast le_zeros ω
    have z' : 1 - (packing (Edge ω) : ℝ)/n ≤ (zeros ω : ℝ)/n := by
      rw [sub_le_iff_le_add, ← add_div, one_le_div hn']; exact z
    by_cases h : ω ∈ B
    · rw [Set.indicator_of_mem h, Pi.one_apply]
      have : (packing (Edge ω) : ℝ)/n ≥ 0 := by positivity
      linarith [measureReal_nonneg (μ := μ) (s := {0})]
    · rw [Set.indicator_of_notMem h]
      have h : ¬ ε/2 < |(zeros ω : ℝ)/n - μ.real {0}| := h
      have := (abs_le.1 (not_lt.1 h)).2
      linarith
  have I := integral_mono (μ := P) .of_finite .of_finite point
  rw [integral_sub (integrable_const _) .of_finite, integral_div, integral_add (integrable_const _) .of_finite,
    integral_indicator_one mB] at I
  simp only [integral_const, probReal_univ, one_smul] at I
  have dev : P.real B < ε/2 := dev
  linarith

/-- **The zero atom is larger than 1 - s².** The number s² is the fraction of vertices with infinite walks in and out. -/
theorem zero_atom_strict (hd : 1 < d) (hw : ModelEdge.Weak d μ) (s0 : 0 < s) (hs : s = 1 - Real.exp (-(d*s))) :
    1 - s^2 < μ.real {0} :=
  (lt_add_of_pos_right _ (gain_pos (zero_lt_one.trans hd) s0)).trans_le (zero_atom_gain hd hw s0 hs)

end SparseLaw.Agenda
