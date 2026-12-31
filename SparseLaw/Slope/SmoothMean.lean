module

public import SparseLaw.Slope.SmoothBound

@[expose] public section


/-! # Differentiation of a finite mass integral through any bounded rank -/
open MeasureTheory Set Filter Topology Real
noncomputable section
namespace SparseLaw.Slope.LogInsert.SmoothBound
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {f : ℝ → Ω → ℝ} {n : ℕ} {M : ℝ}

omit [IsFiniteMeasure μ] in
lemma measurable_prime (m : ∀ u, AEStronglyMeasurable (f u) μ)
    (h : ∀ᵐ z ∂μ, SmoothBound (n+1) (fun u => f u z) M) (u : ℝ) :
    AEStronglyMeasurable (fun z => deriv (fun v => f v z) u) μ := by
  let t := fun i : ℕ => u + 1/((i:ℝ)+1)
  have l : Tendsto t atTop (𝓝[≠] u) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat
      (𝕜 := ℝ)).const_add u,.of_forall fun i => ?_⟩
    exact ne_of_gt (lt_add_of_pos_right _ (by positivity : (0:ℝ) < 1/(i+1)))
  have j (i : ℕ) : AEStronglyMeasurable (fun z => (f (t i) z - f u z)/(t i-u)) μ :=
    by
      simp only [div_eq_mul_inv]
      exact ((m (t i)).sub (m u)).mul aestronglyMeasurable_const
  apply aestronglyMeasurable_of_tendsto_ae atTop j
  filter_upwards [h] with z e
  exact ((e.diff u).tendsto_slope.comp l).congr fun _ => slope_def_field _ _ _

lemma mean (m : ∀ u, AEStronglyMeasurable (f u) μ)
    (h : ∀ᵐ z ∂μ, SmoothBound n (fun u => f u z) M) :
    SmoothBound n (fun u => ∫ z, f u z ∂μ) (M*μ.real univ) := by
  induction n generalizing f with
  | zero =>
    refine zero (continuous_iff_continuousAt.mpr fun u => ?_) fun u => ?_
    · exact tendsto_integral_filter_of_dominated_convergence (fun _ => M)
        (.of_forall m) (.of_forall fun v => h.mono fun _ a => a.val v) (integrable_const _)
        (h.mono fun _ a => a.smooth.continuous.continuousAt.tendsto)
    · exact norm_integral_le_of_norm_le_const (f := f u) (C := M) (h.mono fun _ a => a.val u)
  | succ n ih =>
    let g := fun v z => deriv (fun w => f w z) v
    have j : ∀ v, AEStronglyMeasurable (g v) μ := measurable_prime m h
    refine step (fun v => ?_) (g := fun v => ∫ z, g v z ∂μ) (fun u => ?_)
      (ih j (h.mono fun _ a => a.prime))
    · exact norm_integral_le_of_norm_le_const (f := f v) (C := M) (h.mono fun _ a => a.val v)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := f) (F' := g) (s := univ) (x₀ := u) (bound := fun _ => M) univ_mem
      (.of_forall m) (.of_bound (m _) M (h.mono fun _ a => a.val u)) (j _)
      (h.mono fun _ a v _ => a.prime.val v) (integrable_const _)
      (h.mono fun _ a v _ => a.diff v)).2

end SparseLaw.Slope.LogInsert.SmoothBound
