module

public import SparseLaw.Tree.Existence
public import SparseLaw.Tree.Representation

@[expose] public section


/-! Uniqueness of the stationary law for q > 0 and η > 0.

A fixed law ν is the law of some function on the Poisson tree (`EdgeLaw.exists_on_tree`). Start the recursion from
the values of this function at depth n. By stationarity the message at the root still has law ν. By monotonicity
it lies between the two extremal iterates, which converge to the same limit by `common_limit`. Hence ν is the law
of this limit (`boundary_limit`), which does not depend on ν. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.Stationary
open Stationary.Tree PoissonLaw

variable {d : ℝ≥0} {q η : ℝ} {ν ν' : Measure ℝ}

/-- A fixed law is the law of the common limit x. -/
private theorem Fixed.boundary_limit (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) (h : Fixed d q η ν)
    {x : Env → ℝ} (mx : Measurable x)
    (lim : ∀ᵐ w ∂poisson d, ∀ s, Tendsto (fun n => iter offspring d q η n s w) atTop (𝓝 (x w))) :
    ν = (poisson d).map x := by
  have := h.prob
  let μ := poisson d
  let T := offspring
  have update {y : Env → ℝ} (my : Measurable y) (ey : μ.map y = ν) : μ.map (step T d q η y y) = ν := by
    simp only [μ, T, map_step η q my my] at ey ⊢
    simp only [ey]
    exact h.equation
  have boundary (n : ℕ) : ∃ y : Env → ℝ, Measurable y ∧ μ.map y = ν ∧
      iter T d q η n false ≤ y ∧ y ≤ iter T d q η n true := by
    induction n with
    | zero =>
      obtain ⟨X, R⟩ := EdgeLaw.exists_on_tree hd ν
      have my : Measurable fun w => max (X w) 0 := R.measurable.max measurable_const
      have ey : μ.map (fun w => max (X w) 0) = ν := (Measure.map_congr ((ae_of_ae_map R.aemeasurable
        (R.map_eq.symm ▸ h.nonneg)).mono fun _ => max_eq_left)).trans R.map_eq
      have hy : 0 ≤ fun w => max (X w) 0 := fun _ => le_max_right _ _
      exact ⟨_, measurable_step d η q my my, update my ey, step_bounds (T := T) hd hq he hy hy⟩
    | succ n ih =>
      obtain ⟨y, my, ey, lo, hi⟩ := ih
      have p := (iter_bounds (T := T) hd hq he n false).1
      exact ⟨_, measurable_step d η q my my, update my ey,
        step_mono hd hq he p (p.trans lo) lo hi, step_mono hd hq he (p.trans lo) p hi lo⟩
  choose y my ey lo hi using boundary
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map mx.aemeasurable f.continuous.aestronglyMeasurable]
  have conv : Tendsto (fun n => ∫ w, f (y n w) ∂μ) atTop (𝓝 (∫ w, f (x w) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (f.continuous.measurable.comp (my n)).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun w => f.norm_coe_le_norm (y n w)) ?_
    filter_upwards [lim] with w hw
    exact (f.continuous.tendsto _).comp (tendsto_of_tendsto_of_tendsto_of_le_of_le
      (hw false) (hw true) (lo · w) (hi · w))
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_) conv
  rw [← ey n, integral_map (my n).aemeasurable f.continuous.aestronglyMeasurable]

/-- The stationary law is unique for q > 0 and η > 0. -/
theorem Fixed.unique (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) (h : Fixed d q η ν) (h' : Fixed d q η ν') :
    ν = ν' := by
  obtain ⟨x, mx, _, _, lim⟩ := common_limit hd hq he
  exact (h.boundary_limit hd hq he mx lim).trans (h'.boundary_limit hd hq he mx lim).symm

/-- The stationary first moment. Only positive parameters are used. -/
def mean (d : ℝ≥0) (q η : ℝ) : ℝ :=
  ∫ x, x ∂(Classical.epsilon (Fixed d q η))

/-- Every fixed law has the first moment `mean`. -/
theorem Fixed.mean_eq (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η)
    (h : Fixed d q η ν) : mean d q η = ∫ x, x ∂ν := by
  rw [mean, Fixed.unique hd hq he (Classical.epsilon_spec ⟨ν, h⟩) h]

end SparseLaw.Stationary
