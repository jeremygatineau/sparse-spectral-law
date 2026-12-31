module

public import SparseLaw.Slope.CubicOperator
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The critical harmonic weight before and after the length -/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Cubic
open Slightly

variable {a : ℝ} {ν : Measure ℝ≥0∞} [IsProbabilityMeasure ν]

def mean (ν : Measure ℝ≥0∞) (t : ℝ) := ∫ y, kernel 1 t y.toReal ∂ν

lemma mkern (t : ℝ) : Measurable (fun y : ℝ≥0∞ => kernel 1 t y.toReal) := by
  unfold kernel; fun_prop

lemma kern_le {t : ℝ} (p : 0 ≤ t) (y : ℝ≥0∞) : ‖kernel 1 t y.toReal‖ ≤ 1 := by
  obtain ⟨h,k⟩ := kernel_bound p (ENNReal.toReal_nonneg (a := y))
  rwa [Real.norm_of_nonneg h]

lemma ikern {t : ℝ} (p : 0 ≤ t) : Integrable (fun y => kernel 1 t y.toReal) ν :=
  .of_bound (mkern _).aestronglyMeasurable 1 (.of_forall (kern_le p))

lemma mean_le {t : ℝ} (p : 0 ≤ t) : ‖mean ν t‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa using integral_mono_ae (ikern (ν := ν) p).norm (integrable_const (1:ℝ))
    (.of_forall (kern_le p))

lemma mean_cont : Continuous (fun u => mean ν (exp u)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun v => (mkern _).aestronglyMeasurable)
    (.of_forall fun v => .of_forall (kern_le (exp_pos v).le)) (integrable_const _) ?_
  refine .of_forall fun z => (show Continuous (fun v => kernel 1 (exp v) z.toReal) by
    unfold kernel; fun_prop (disch := first | positivity | intro v; positivity)).continuousAt.tendsto

def weight (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] : Test :=
  C1.bounded _ (mean_cont (ν := mix ν)) 1 fun u => mean_le (exp_pos u).le

lemma positive (F : Fixed a ν) (u : ℝ) : 0 < weight ν u := by
  have h : ∀ᵐ y ∂mix ν, 0 < kernel 1 (exp u) y.toReal := by
    filter_upwards [(F.tame.before F.eq).ne] with y hy
    have k := ENNReal.toReal_pos hy.1 hy.2
    unfold kernel; positivity
  refine (integral_pos_iff_support_of_nonneg_ae (h.mono fun _ b => b.le)
    (ikern (exp_pos u).le)).mpr ?_
  exact lt_of_lt_of_le (by simp : (0:ℝ≥0∞) < mix ν univ)
    (measure_mono_ae (h.mono fun _ p _ => p.ne'))

/-- In a weighted branch the independent factor can be joined to the
output in H to give one more draw from the fixed law. -/
theorem length (F : Fixed a ν) {t : ℝ} (p : 0 < t) :
    (∫ s, weight ν (log (exp (a/3*s)*t)) ∂expo) = mean ν t := by
  let f (z : ℝ × ℝ≥0∞) := grow a z.1 * z.2
  have m : Measurable f := step_meas
  have i : Integrable (fun z => kernel 1 t (f z).toReal) (expo.prod (mix ν)) :=
    .of_bound ((mkern _).comp m).aestronglyMeasurable 1 (.of_forall fun _ => kern_le p.le _)
  have e : mean ν t = ∫ z, kernel 1 t (f z).toReal ∂expo.prod (mix ν) := by
    have w : (expo.prod (mix ν)).map f = ν := F.eq
    exact (congrArg (fun μ => mean μ t) w.symm).trans
      (integral_map m.aemeasurable (mkern t).aestronglyMeasurable)
  rw [e,integral_prod _ i]
  refine integral_congr_ae (.of_forall fun s => ?_)
  change mean (mix ν) (exp (log (exp (a/3*s)*t))) = _
  rw [exp_log (by positivity)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [f,grow,ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,kernel]
  ring

end SparseLaw.Slope.LogInsert.Cubic
