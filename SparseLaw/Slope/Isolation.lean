module

public import SparseLaw.Slope.LiveComparison

@[expose] public section


/-! # Local isolation among actual nonzero fixed laws

At equal prices the comparison vanishes on all primitives. The sine
and cosine tests suffice to recover the law of the live logarithm.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert
open PoissonLaw Survival Stationary Segment
variable {y z : RealLaw}

private lemma recover {f g h : ℝ → ℝ} {M N : ℝ}
    (d : ∀ x, HasDerivAt f (g x) x) (j : ∀ x, HasDerivAt g (h x) x) (c : Continuous h)
    (l : ∀ x, |f x| ≤ 1) (k : ∀ x, |g x| ≤ M) (u : ∀ x, |h x| ≤ N)
    (H : ∀ k : C1, live z (anti k.val) = live y (anti k.val)) :
    live z f = live y f := by
  have cg := continuous_iff_continuousAt.mpr fun x => (j x).continuousAt
  have cf := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  let t : C1 := ⟨(C1.bounded g cg _ k,C1.bounded h c _ u),fun x => j x⟩
  have e (x : ℝ) : anti t.val x = f x - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => d y) (cg.intervalIntegrable _ _)
  have v (a : RealLaw) : live a (anti t.val) = live a f - f 0 := by
    have i : Integrable (fun x => f (log x)) a.law :=
      .of_bound (cf.measurable.comp measurable_log).aestronglyMeasurable 1 (.of_forall fun _ => l _)
    unfold live
    simp only [e]
    rw [integral_sub i (integrable_const _),integral_const,probReal_univ,one_smul]
  exact sub_left_injective ((v z).symm.trans ((H t).trans (v y)))

theorem log_determine (H : ∀ k : C1, live z (anti k.val) = live y (anti k.val)) :
    logLaw z = logLaw y := by
  apply Subtype.ext
  change (logLaw z : Measure ℝ) = (logLaw y : Measure ℝ)
  apply Measure.ext_of_charFun
  ext1 t
  have p x := (hasDerivAt_id' x).const_mul t
  have q (x : ℝ) : HasDerivAt (fun v => t*v) t x := by simpa using p x
  have v (m : RealLaw) :
      charFun (logLaw m : Measure ℝ) t =
        ∫ x, Complex.exp (↑(t*log x)*Complex.I) ∂m.law := by
    change charFun (m.law.map log) t = _
    rw [charFun_apply_real,integral_map measurable_log.aemeasurable (by fun_prop)]
    simp only [Complex.ofReal_mul]
  have i (m : RealLaw) :
      Integrable (fun x => Complex.exp (↑(t*log x)*Complex.I)) m.law :=
    .of_bound (by fun_prop) 1 (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [v,v]
  apply Complex.ext
  · rw [← RCLike.re_to_complex,← RCLike.re_to_complex,← integral_re (i z),← integral_re (i y)]
    simp only [RCLike.re_to_complex,Complex.exp_ofReal_mul_I_re]
    refine recover (f := fun x => cos (t*x)) (M := |t|) (N := |t| *|t|)
      (fun x => (q x).cos) (fun x => (q x).sin.neg.mul_const t) (by fun_prop)
      (fun _ => abs_cos_le_one _) ?_ ?_ H
    · intro x
      rw [abs_mul,abs_neg]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)
    · intro x
      simp only [abs_mul,abs_neg]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
        (abs_nonneg _)
  · rw [← RCLike.im_to_complex,← RCLike.im_to_complex,← integral_im (i z),← integral_im (i y)]
    simp only [RCLike.im_to_complex,Complex.exp_ofReal_mul_I_im]
    refine recover (f := fun x => sin (t*x)) (M := |t|) (N := |t| *|t|)
      (fun x => (q x).sin) (fun x => (q x).cos.mul_const t) (by fun_prop)
      (fun _ => abs_sin_le_one _) ?_ ?_ H
    · intro x
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
    · intro x
      simp only [abs_mul,abs_neg]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))
        (abs_nonneg _)

namespace Base
variable (b : Base) {s : ℝ}

theorem isolated (H : Split s b.a z) :
    ∃ U ∈ 𝓝 (logLaw z), ∃ V ∈ 𝓝 b.q,
      ∀ ⦃a c y w : RealLaw⦄, Split s a y → Split s c w → logLaw y ∈ U → logLaw w ∈ U →
        ∀ ⦃p : ℝ⦄, 0 < p → p ∈ V → Fixed b.d p 0 a.law → Fixed b.d p 0 c.law → a = c := by
  obtain ⟨L,_,U,u,V,v,D⟩ := b.compare_live H
  refine ⟨U,u,V,v,?_⟩
  intro a c y w A B Y W p hp pv F G
  have e : logLaw y = logLaw w := by
    apply log_determine
    intro f
    have t := D A B Y W hp pv F G f
    rw [sub_self,abs_zero,mul_zero,abs_nonpos_iff,mul_eq_zero] at t
    exact (sub_eq_zero.mp (t.resolve_left H.pos.ne')).symm
  let hs : s ∈ Ioc (0:ℝ) 1 := ⟨H.pos,H.le⟩
  exact (full_live A hs).symm.trans ((congrArg (full hs) e).trans (full_live B hs))

end Base
end SparseLaw.Slope.LogInsert
