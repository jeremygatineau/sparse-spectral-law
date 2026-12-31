module

public import SparseLaw.Slope.PrimitiveMaps
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

@[expose] public section


/-! # The centred smooth tests separate equal-mass log laws

At every rank the derivatives of sine and cosine at each fixed
frequency are bounded. Their centred primitives recover the real
and imaginary parts of the characteristic function.
-/
open MeasureTheory Real
noncomputable section
namespace SparseLaw.Slope.LogInsert.Weak

lemma waves (t : ℝ) (n : ℕ) :
    ∃ M : ℝ, SmoothBound n (fun u => cos (t*u)) M ∧
      SmoothBound n (fun u => sin (t*u)) M := by
  have d (x : ℝ) : HasDerivAt (fun v => t*v) t x := by simpa using (hasDerivAt_id' x).const_mul t
  induction n with
  | zero => exact ⟨1,SmoothBound.zero (by fun_prop) (fun _ => abs_cos_le_one _),
      SmoothBound.zero (by fun_prop) (fun _ => abs_sin_le_one _)⟩
  | succ n ih =>
    obtain ⟨M,h,j⟩ := ih
    refine ⟨max 1 (|t| * M),SmoothBound.step
      (fun _ => (abs_cos_le_one _).trans (le_max_left _ _)) (g := fun u => -t*sin (t*u))
      (fun u => (d u).cos.congr_deriv (by ring)) ?_,SmoothBound.step
      (fun _ => (abs_sin_le_one _).trans (le_max_left _ _)) (g := fun u => t*cos (t*u))
      (fun u => (d u).sin.congr_deriv (mul_comm _ _)) ?_⟩
    · exact (j.scale (-t)).mono (by rw [abs_neg]; exact le_max_right _ _)
    exact (h.scale t).mono (le_max_right _ _)

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {n : ℕ}

theorem recover (h : Integrable (fun x => x) μ) (j : Integrable (fun x => x) ν)
    (m : μ Set.univ = ν Set.univ) (e : centre n μ = centre n ν) {f : ℝ → ℝ}
    {M : ℝ} (s : SmoothBound (n+2) f M) : (∫ x, f x ∂μ) = ∫ x, f x ∂ν := by
  let K := M+1
  have p : 0 < K := add_pos_of_nonneg_of_pos s.nn one_pos
  have b := s.prime.mono (le_add_of_nonneg_right zero_le_one)
  let t := scale p (k := b.toC1) b
  have r (u : ℝ) : K * anti t.k.val u = f u - f 0 :=
    (unscale p (k := b.toC1) b u).trans (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v _ => s.diff v) (s.prime.smooth.continuous.intervalIntegrable _ _))
  have i (ρ : Measure ℝ) [IsFiniteMeasure ρ] : Integrable f ρ :=
    .of_bound s.smooth.continuous.aestronglyMeasurable M (.of_forall s.val)
  have a := congrArg (fun σ => K * eval t σ) e
  simp only [centred h,centred j,← integral_const_mul,r,integral_sub (i _) (integrable_const _),
    integral_const,Measure.real,m] at a
  exact sub_left_injective a

theorem separate (h : Integrable (fun x => x) μ) (j : Integrable (fun x => x) ν)
    (m : μ Set.univ = ν Set.univ) (e : centre n μ = centre n ν) : μ = ν := by
  apply Measure.ext_of_charFun
  ext1 t
  obtain ⟨M,l,r⟩ := waves t (n+2)
  have v (ρ : Measure ℝ) : charFun ρ t = ∫ x, Complex.exp (↑(t*x)*Complex.I) ∂ρ := by
    rw [charFun_apply_real]
    simp only [Complex.ofReal_mul]
  have i (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      Integrable (fun x => Complex.exp (↑(t*x)*Complex.I)) ρ :=
    .of_bound (by fun_prop) 1 (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [v,v]
  apply Complex.ext
  · rw [← RCLike.re_to_complex,← RCLike.re_to_complex,← integral_re (i μ),← integral_re (i ν)]
    simp only [RCLike.re_to_complex,Complex.exp_ofReal_mul_I_re]
    exact recover h j m e l
  rw [← RCLike.im_to_complex,← RCLike.im_to_complex,← integral_im (i μ),← integral_im (i ν)]
  simp only [RCLike.im_to_complex,Complex.exp_ofReal_mul_I_im]
  exact recover h j m e r

end SparseLaw.Slope.LogInsert.Weak
