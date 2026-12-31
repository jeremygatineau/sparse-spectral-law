module

public import SparseLaw.Tree.BranchingLimit

@[expose] public section


/-! The zero atom of the branching limit W is extinction of the tree of V-descendants.

Let p(X) = P(X = 0) for X ≥ 0. The normalized child sum S X vanishes iff X vanishes at every V-child.
There is a Poisson(d) number of children, and they are independent. So p(S X) = exp(d (p(X) - 1)), the
generating function of the Poisson law at p(X) (`zero_side`). By convexity of exp, the equation
p = exp(d (p - 1)) has at most one root below 1 (`root_unique`).

* W = S W and E W = 1, so P(W = 0) is a root below 1 (`Limit.extinction_probability`).
* P(G_n = 0) increases in n to a root, which is at most P(W = 0). So the two roots agree, and W = 0 only
  if some generation is empty (`Limit.extinction`). -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.Stationary.Tree
open PoissonMoments AmplitudeEdge
local notation "G" => normalizedGeneration

variable {d : ℝ≥0} {W : Env → ℝ}

/-- The generating function of the Poisson law. -/
private lemma pgf_sum (d : ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n => poissonWeight d n * x^n) (Real.exp (d*(x-1))) := by
  let r : ℝ≥0 := ⟨d*x, by positivity⟩
  have H := (hasSum_poissonWeight r).mul_left (Real.exp (d*(x-1)))
  rw [mul_one] at H
  refine H.congr_fun fun n => ?_
  simp only [poissonWeight, show (r:ℝ) = d*x from rfl, mul_pow]
  rw [← mul_div_assoc, ← mul_assoc, ← Real.exp_add, show (d:ℝ)*(x-1) + -(d*x) = -d by ring]
  ring

/-- A child sum of a nonnegative function vanishes iff the function vanishes at all children. -/
lemma side_eq_zero (hd : 0 < (d:ℝ)) {X : Env → ℝ} (nn : ∀ w, 0 ≤ X w) (b : Bool) (w : Env) :
    side d b X w = 0 ↔ ∀ i, X (offspring.child w b i) = 0 := by
  simp [side, branchInput, LogRatio.Tree.avg, hd.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => nn (offspring.child w b i)]

/-- The zero atom of a child sum. -/
lemma zero_side (hd : 0 < (d:ℝ)) {X : Env → ℝ} (mx : Measurable X) (nn : ∀ᵐ w ∂poisson d, 0 ≤ X w) :
    (poisson d).real {w | side d true X w = 0} = Real.exp (d*((poisson d).real {w | X w = 0} - 1)) := by
  have S := (root_step d 0 mx).2
  have z : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  have int {Y : Env → ℝ} (mY : Measurable Y) : (∫ w, Set.indicator {0} 1 (Y w) ∂poisson d) =
      (poisson d).real {w | Y w = 0} := integral_indicator_one (mY z)
  have H := (side_mixture (d := d) mx true).hasSum_integral (measurable_side mx).aemeasurable
    (fun i => (S.measurable i).aemeasurable) (measurable_one.indicator z)
    ((integrable_const 1).indicator (measurable_side mx z))
  rw [int (measurable_side mx)] at H
  refine H.unique ((pgf_sum d measureReal_nonneg).congr_fun fun n => ?_)
  have mi : Measurable (input (childMessage X) 0 d n) :=
    measurable_const.add ((Finset.measurable_fun_sum (Finset.range n)
      fun i _ => S.measurable i).div_const (d:ℝ))
  have e : {w | input (childMessage X) 0 d n w = 0} =ᵐ[poisson d]
      ⋂ i ∈ Finset.range n, childMessage X i ⁻¹' {0} := by
    filter_upwards [ae_all_iff.mpr (S.child_nonneg nn)] with w hw
    change input (childMessage X) 0 d n w = 0 ↔ w ∈ ⋂ i ∈ Finset.range n, childMessage X i ⁻¹' {0}
    simp [input, hd.ne', Finset.sum_eq_zero_iff_of_nonneg fun i _ => hw i]
  have a (i) : poisson d (childMessage X i ⁻¹' {0}) = poisson d {w | X w = 0} :=
    (S.children i).measure_mem_eq z
  rw [int mi, measureReal_congr e, measureReal_def, S.iid.measure_inter_preimage_eq_mul (Finset.range n)
    (sets := fun _ => {0}) fun _ _ => z]
  simp [a, measureReal_def]

/-- The equation p = exp(d (p - 1)) has at most one root below 1. -/
private lemma root_unique (hd : 0 < (d:ℝ)) {p q : ℝ} (h : p < q) (q1 : q < 1)
    (hp : p = Real.exp (d*(p-1))) : q ≠ Real.exp (d*(q-1)) := by
  have s : 0 < 1-p := by linarith
  have c := strictConvexOn_exp.2 (Set.mem_univ (d*(p-1))) (Set.mem_univ 0)
    (mul_ne_zero hd.ne' (by linarith : p-1 < 0).ne) (div_pos (by linarith) s : 0 < (1-q)/(1-p))
    (div_pos (by linarith) s : 0 < (q-p)/(1-p)) (by field_simp; ring)
  simp only [smul_eq_mul, ← hp, Real.exp_zero, mul_zero, add_zero, mul_one] at c
  rw [show (1-q)/(1-p)*(d*(p-1)) = d*(q-1) by field_simp; ring,
    show (1-q)/(1-p)*p + (q-p)/(1-p) = q by field_simp; ring] at c
  exact c.ne'

/-- The limit is nonnegative. -/
lemma Limit.nonneg (L : Limit d W) (hd : 0 < (d:ℝ)) : ∀ᵐ w ∂poisson d, 0 ≤ W w :=
  L.path.mono fun w h => ge_of_tendsto h (.of_forall fun n => offspring.gen_nonneg hd n w)

/-- W is positive with positive probability, as E W = 1. -/
lemma Limit.survival (L : Limit d W) (hd : 0 < (d:ℝ)) : 0 < (poisson d).real {w | 0 < W w} := by
  refine measureReal_nonneg.lt_of_ne' fun h => ?_
  have z : ∀ᵐ w ∂poisson d, W w = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h),
      L.nonneg hd] with w a b using le_antisymm (not_lt.mp a) b
  simpa [integral_congr_ae z] using L.unit

/-- P(W = 0) is a root below 1. -/
private lemma Limit.atom (L : Limit d W) (hd : 0 < (d:ℝ)) :
    (poisson d).real {w | W w = 0} < 1 ∧
      (poisson d).real {w | W w = 0} = Real.exp (d*((poisson d).real {w | W w = 0} - 1)) := by
  constructor
  · have sub : {w | W w = 0} ⊆ {w | 0 < W w}ᶜ := fun w h => Eq.not_gt h
    have m := measureReal_mono (μ := poisson d) sub
    rw [probReal_compl_eq_one_sub (measurableSet_lt measurable_const L.meas)] at m
    linarith [L.survival hd]
  · rw [← zero_side hd L.meas (L.nonneg hd)]
    exact measureReal_congr (L.fixed.mono fun w h => by
      change W w = 0 ↔ side d true W w = 0
      rw [h, branchInput_side, zero_add])

/-- An empty generation has no descendants. -/
lemma zero_mono (hd : 0 < (d:ℝ)) : Monotone (fun n => {w | G d n w = 0}) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => intro w h; exact absurd h one_ne_zero
  | succ n ih =>
    have H n w : G d (n+1) w = 0 ↔ ∀ i, G d n (offspring.child w true i) = 0 := by
      rw [nextG]; exact side_eq_zero hd (offspring.gen_nonneg hd n) true w
    exact fun w h => (H _ w).mpr fun i => ih ((H _ w).mp h i)

/-- The event that some generation is empty implies W = 0. -/
private lemma Limit.extinct_le (L : Limit d W) (hd : 0 < (d:ℝ)) :
    (⋃ n, {w | G d n w = 0} : Set Env) ≤ᵐ[poisson d] {w | W w = 0} :=
  L.path.mono fun w hw hu => by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hu
    exact tendsto_nhds_unique hw (tendsto_const_nhds.congr'
      ((eventually_ge_atTop n).mono fun _ hi => (show G d _ w = 0 from zero_mono hd hi hn).symm))

/-- A zero amplitude is equivalent almost surely to an empty finite V generation: both events have the
same probability, since both probabilities solve p = exp(d (p - 1)). -/
theorem Limit.extinction (L : Limit d W) (hd : 0 < (d:ℝ)) :
    ∀ᵐ w ∂poisson d, W w = 0 ↔ ∃ n, G d n w = 0 := by
  let D := ⋃ n, {w | G d n w = 0}
  have lim : Tendsto (fun n => (poisson d).real {w | G d n w = 0}) atTop (𝓝 ((poisson d).real D)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop (zero_mono hd))
  have root := tendsto_nhds_unique ((lim.comp (tendsto_add_atTop_nat 1)).congr fun n => by
    dsimp only [Function.comp]
    rw [nextG]; exact zero_side hd (measurable_G d n) (.of_forall (offspring.gen_nonneg hd n)))
    ((lim.sub_const 1).const_mul (d:ℝ)).rexp
  obtain ⟨p1, hp⟩ := L.atom hd
  have ge : poisson d {w | W w = 0} ≤ poisson d D :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (not_lt.mp fun h => root_unique hd h p1 root hp)
  have mD : MeasurableSet D := .iUnion fun n => measurable_G d n (measurableSet_singleton 0)
  filter_upwards [ae_eq_of_ae_subset_of_measure_ge (L.extinct_le hd) ge mD.nullMeasurableSet
    (measure_ne_top _ _)] with w hw
  exact Iff.trans hw.symm Set.mem_iUnion

/-- It is unlikely that W = 0 while generation n is not yet empty. -/
theorem Limit.late_extinction (L : Limit d W) (hd : 0 < (d:ℝ)) :
    Tendsto (fun n => (poisson d).real ({w | W w = 0} \ {w | G d n w = 0})) atTop (𝓝 0) := by
  have z : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  have t := tendsto_measure_iInter_atTop (μ := poisson d)
    (fun n => ((L.meas z).diff (measurable_G d n z)).nullMeasurableSet)
    (fun _ _ h => Set.sdiff_subset_sdiff_right (zero_mono hd h)) ⟨0, measure_ne_top _ _⟩
  have e : poisson d (⋂ n, W ⁻¹' {0} \ G d n ⁻¹' {0}) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.mpr ((L.extinction hd).mono fun w hw h => ?_)
    have h := Set.mem_iInter.mp h
    obtain ⟨n, hn⟩ := hw.mp (h 0).1
    exact (h n).2 hn
  rw [e] at t
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t

/-- The extinction probability P(W = 0) is the unique root below 1 of p = exp(d(p − 1)), and it is
positive. -/
theorem Limit.extinction_probability (L : Limit d W) (hd : 0 < (d:ℝ)) :
    let p := (poisson d).real {w | W w = 0}
    0 < p ∧ p < 1 ∧ p = Real.exp (d*(p-1)) ∧
      ∀ q : ℝ, q < 1 → q = Real.exp (d*(q-1)) → q = p := by
  obtain ⟨lt, fp⟩ := L.atom hd
  refine ⟨fp ▸ Real.exp_pos _, lt, fp, fun q hq e => ?_⟩
  rcases lt_trichotomy q ((poisson d).real {w | W w = 0}) with h | h | h
  · exact absurd fp (root_unique hd h lt e)
  · exact h
  · exact absurd e (root_unique hd h hq fp)

end SparseLaw.Stationary.Tree
