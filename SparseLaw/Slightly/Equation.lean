module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Moments.Basic
public import SparseLaw.Tree.Stationary
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.Independence.Integration

@[expose] public section


/-! # A closed equation for the law of one message

Let X = V/(q + U V) be a stationary message at mean degree d and regularization η. The inputs are η plus a
Poisson sum of independent messages, divided by d. Two transforms of the law of X fit together:

* a(s) = E[1 - exp(-s X)] describes the inputs, since E exp(-s V) = exp(-(s η + d a(s/d))) (`laplace_input`);
* φ(t) = E exp(-t/X) describes the step, since 1/X = U + q/V gives φ(t) = E exp(-t U) E exp(-t q/V)
  (`phi_split`).

Let S be exponential with mean one, so that E exp(-S y) = 1/(1 + y). The mean of V/(V + t q) can be computed
in both ways. This gives an equation for X alone (`closed_equation`):

  E[φ(S t) exp(S t η + d a(S t/d))] = 1 - E exp(-(S η/(t q) + d a(S/(t q d)))).

It is the starting point for the limit d → 1. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly
open Stationary PoissonMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℝ≥0} {q η s t : ℝ} {p : Inputs Ω}

/-- a(s) = E[1 - exp(-s X)]. -/
def lap (μ : Measure Ω) (X : Ω → ℝ) (s : ℝ) : ℝ := ∫ i, (1 - Real.exp (-(s * X i))) ∂μ

/-- φ(t) = E exp(-t/X). -/
def phi (μ : Measure Ω) (X : Ω → ℝ) (t : ℝ) : ℝ := ∫ i, Real.exp (-(t / X i)) ∂μ

/-- Both transforms are measurable in their argument. -/
lemma lap_meas [SFinite μ] {X : Ω → ℝ} (mX : AEMeasurable X μ) : Measurable (lap μ X) := by
  have e : lap μ X = lap μ (mX.mk X) := funext fun s => integral_congr_ae (mX.ae_eq_mk.mono fun i hi => by
    simp only [hi])
  have := mX.measurable_mk
  rw [e]
  exact (StronglyMeasurable.integral_prod_right (f := fun s i => 1 - Real.exp (-(s * mX.mk X i)))
    (by unfold Function.uncurry; fun_prop : Measurable _).stronglyMeasurable).measurable

lemma phi_meas [SFinite μ] {X : Ω → ℝ} (mX : AEMeasurable X μ) : Measurable (phi μ X) := by
  have e : phi μ X = phi μ (mX.mk X) := funext fun s => integral_congr_ae (mX.ae_eq_mk.mono fun i hi => by
    simp only [hi])
  have := mX.measurable_mk
  rw [e]
  exact (StronglyMeasurable.integral_prod_right (f := fun s i => Real.exp (-(s / mX.mk X i)))
    (by unfold Function.uncurry; fun_prop : Measurable _).stronglyMeasurable).measurable

/-- The exponential law with mean one. -/
def expo : Measure ℝ := (volume.restrict (Set.Ioi 0)).withDensity fun s => ENNReal.ofReal (Real.exp (-s))

lemma expo_integral (f : ℝ → ℝ) : ∫ s, f s ∂expo = ∫ s in Set.Ioi (0:ℝ), Real.exp (-s) * f s := by
  rw [expo, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

instance : IsProbabilityMeasure expo := by
  constructor
  rw [expo, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
        (.of_forall fun _ => (Real.exp_pos _).le),
    integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

lemma expo_integrable {f : ℝ → ℝ} :
    Integrable f expo ↔ IntegrableOn (fun s => Real.exp (-s) * f s) (Set.Ioi 0) := by
  rw [expo, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, IntegrableOn]

/-- The moments of S. -/
lemma expo_rpow {k : ℝ} (hk : -1 < k) : Integrable (fun s => s^k) expo ∧ ∫ s, s^k ∂expo = Real.Gamma
    (k+1) := by
  have := Real.GammaIntegral_convergent (s := k+1) (by linarith)
  rw [add_sub_cancel_right] at this
  exact ⟨expo_integrable.2 this, by rw [expo_integral, Real.Gamma_eq_integral (by linarith),
      add_sub_cancel_right]⟩

lemma expo_pow (k : ℕ) : Integrable (fun s => s^k) expo ∧ ∫ s, s^k ∂expo = k.factorial := by
  have := expo_rpow (k := k) (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
  simpa only [Real.rpow_natCast, Real.Gamma_nat_eq_factorial] using this

lemma expo_pos : ∀ᵐ s ∂expo, 0 < s :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

/-- The generating function of the Poisson law. -/
private lemma pgf (d : ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n => poissonWeight d n * x^n) (Real.exp (d*(x-1))) := by
  let r : ℝ≥0 := ⟨d*x, by positivity⟩
  have H := (hasSum_poissonWeight r).mul_left (Real.exp (d*(x-1)))
  rw [mul_one] at H
  refine H.congr_fun fun n => ?_
  simp only [poissonWeight, show (r:ℝ) = d*x from rfl, mul_pow]
  rw [← mul_div_assoc, ← mul_assoc, ← Real.exp_add, show (d:ℝ)*(x-1) + -(d*x) = -d by ring]
  ring

/-- E exp(-S y) = 1/(1 + y). -/
lemma expo_exp {y : ℝ} (hy : 0 ≤ y) : ∫ s, Real.exp (-(s*y)) ∂expo = 1/(1+y) := by
  have hp : 0 < 1+y := by linarith
  have I := integral_exp_mul_Ioi (neg_neg_iff_pos.2 hp) 0
  rw [mul_zero, Real.exp_zero, neg_div_neg_eq] at I
  rw [expo_integral, ← I]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [← Real.exp_add]
  exact congrArg Real.exp (by ring)

/-- The mean over S of the transform of Z ≥ 0. -/
lemma expo_fubini [IsFiniteMeasure μ] {Z : Ω → ℝ} (mZ : AEMeasurable Z μ) (hZ : ∀ᵐ i ∂μ, 0 ≤ Z i) :
    ∫ s, ∫ i, Real.exp (-(s * Z i)) ∂μ ∂expo = ∫ i, 1/(1 + Z i) ∂μ := by
  rw [integral_integral_swap]
  · exact integral_congr_ae (hZ.mono fun i hi => expo_exp hi)
  · have m : AEMeasurable (fun z : ℝ × Ω => Z z.2) (expo.prod μ) :=
      mZ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    refine .of_bound (measurable_fst.aemeasurable.mul m).neg.exp.aestronglyMeasurable 1 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae expo_pos,
        Measure.quasiMeasurePreserving_snd.ae hZ] with z s v
    rw [Function.uncurry, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg s.le v))

section law
variable [IsProbabilityMeasure μ] (h : Law μ d q η p)
include h

/-- **The Laplace transform of an input.** -/
theorem laplace_input (hd : 0 < (d:ℝ)) (he : 0 < η) (hs : 0 ≤ s) :
    ∫ i, Real.exp (-(s * p.V i)) ∂μ = Real.exp (-(s*η + d * lap μ (p.X q) (s/d))) := by
  have mX := (h.children 0).aemeasurable_snd
  have mV := h.copies.aemeasurable_snd
  have b {Y : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (mY : AEMeasurable Y μ) (hY : ∀ᵐ i ∂μ, 0 ≤ Y i) :
      Integrable (fun i => Real.exp (-(c * Y i))) μ := by
    refine .of_bound (by fun_prop) 1 (hY.mono fun i hi => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc hi))
  have vp := (h.positive he).mono fun _ k => k.2.le
  set x := ∫ i, Real.exp (-(s/d * p.X q i)) ∂μ with hx
  have x0 : 0 ≤ x := integral_nonneg fun _ => (Real.exp_pos _).le
  have la : lap μ (p.X q) (s/d) = 1 - x := by
    rw [lap, integral_sub (integrable_const _) (b (by positivity) mX h.nonneg)]; simp [hx]
  have S := h.mix.hasSum_integral mV (fun i => (h.measurable i).aemeasurable)
    (f := fun v => Real.exp (-(s*v))) (by fun_prop) (b hs mV vp)
  have T := (pgf d x0).mul_left (Real.exp (-(s*η)))
  rw [← Real.exp_add] at T
  rw [la]
  refine (S.unique (T.congr_fun fun n => ?_)).trans (congrArg Real.exp (by ring))
  -- n independent children
  have one (i : ℕ) : mgf (p.child i) μ (-(s/d)) = x := by
    rw [mgf, hx]
    simp only [neg_mul]
    exact ((h.children i).comp (u := fun y => Real.exp (-(s/d*y))) (by fun_prop)).integral_eq
  have M := h.iid.mgf_sum (t := -(s/d)) h.measurable (Finset.range n)
  simp only [one, Finset.prod_const, Finset.card_range] at M
  rw [← M, mgf, mul_left_comm, ← integral_const_mul (Real.exp (-(s*η)))]
  refine congrArg _ (integral_congr_ae (.of_forall fun i => ?_))
  simp only [input, ← Real.exp_add, Finset.sum_apply]
  exact congrArg Real.exp (by field_simp; ring)

/-- The same transform for the other input. -/
theorem laplace_input' (hd : 0 < (d:ℝ)) (he : 0 < η) (hs : 0 ≤ s) :
    ∫ i, Real.exp (-(s * p.U i)) ∂μ = Real.exp (-(s*η + d * lap μ (p.X q) (s/d))) := by
  rw [← laplace_input h hd he hs]
  exact (h.copies.comp (u := fun y => Real.exp (-(s*y))) (by fun_prop)).integral_eq

/-- **The step in the transform φ.** -/
theorem phi_split (hd : 0 < (d:ℝ)) (he : 0 < η) (ht : 0 ≤ t) :
    phi μ (p.X q) t = Real.exp (-(t*η + d * lap μ (p.X q) (t/d))) * ∫ i, Real.exp (-(t*q / p.V i)) ∂μ := by
  rw [← laplace_input' h hd he ht]
  have I : IndepFun (fun i => Real.exp (-(t * p.U i))) (fun i => Real.exp (-(t*q / p.V i))) μ :=
    h.independent.comp (φ := fun y => Real.exp (-(t*y))) (ψ := fun y => Real.exp (-(t*q/y))) (by fun_prop)
        (by fun_prop)
  have mU := h.copies.aemeasurable_fst
  have mV := h.copies.aemeasurable_snd
  rw [← I.integral_fun_mul_eq_mul_integral (by fun_prop)
    ((mV.const_div _).neg.exp).aestronglyMeasurable]
  refine integral_congr_ae ((h.positive he).mono fun i ⟨u, v⟩ => ?_)
  simp only [← Real.exp_add, Inputs.X]
  refine congrArg Real.exp ?_
  field_simp
  ring

/-- **The closed equation for the law of one message.** -/
theorem closed_equation (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) (ht : 0 < t) :
    ∫ s, phi μ (p.X q) (s*t) * Real.exp (s*t*η + d * lap μ (p.X q) (s*t/d)) ∂expo =
      1 - ∫ s, Real.exp (-(s/(t*q)*η + d * lap μ (p.X q) (s/(t*q)/d))) ∂expo := by
  have mV := h.copies.aemeasurable_snd
  have vp := (h.positive he).mono fun _ k => k.2
  have fub {f : ℝ → ℝ} (mf : Measurable f) (pos : ∀ v, 0 < v → 0 ≤ f v) :
      ∫ s, ∫ i, Real.exp (-(s * f (p.V i))) ∂μ ∂expo = ∫ i, 1/(1 + f (p.V i)) ∂μ :=
    expo_fubini (mf.comp_aemeasurable mV) (vp.mono fun i hi => pos _ hi)
  have int {f : ℝ → ℝ} (mf : Measurable f) (pos : ∀ v, 0 < v → 0 ≤ f v) : Integrable
      (fun i => 1/(1 + f (p.V i))) μ := by
    refine .of_bound ((measurable_const.div (measurable_const.add mf)).comp_aemeasurable
      mV).aestronglyMeasurable 1
      (vp.mono fun i hi => ?_)
    have := pos _ hi
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (le_add_of_nonneg_right this) (by positivity)
  have left : ∫ s, phi μ (p.X q) (s*t) * Real.exp (s*t*η + d * lap μ (p.X q) (s*t/d)) ∂expo =
      ∫ s, ∫ i, Real.exp (-(s * (t*q/p.V i))) ∂μ ∂expo := by
    refine integral_congr_ae (expo_pos.mono fun s hs => ?_)
    simp only
    rw [phi_split h hd he (mul_pos hs ht).le, mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        one_mul]
    exact integral_congr_ae (.of_forall fun i => congrArg Real.exp (by ring))
  have right : ∫ s, Real.exp (-(s/(t*q)*η + d * lap μ (p.X q) (s/(t*q)/d))) ∂expo =
      ∫ s, ∫ i, Real.exp (-(s * (p.V i/(t*q)))) ∂μ ∂expo := by
    refine integral_congr_ae (expo_pos.mono fun s hs => ?_)
    simp only
    rw [← laplace_input h hd he (by positivity)]
    exact integral_congr_ae (.of_forall fun i => congrArg Real.exp (by ring))
  have m1 : Measurable fun v : ℝ => t*q/v := by fun_prop
  have m2 : Measurable fun v : ℝ => v/(t*q) := by fun_prop
  have p1 (v : ℝ) (hv : 0 < v) : 0 ≤ t*q/v := by positivity
  have p2 (v : ℝ) (hv : 0 < v) : 0 ≤ v/(t*q) := by positivity
  rw [left, right, fub m1 p1, fub m2 p2, eq_sub_iff_add_eq, ← integral_add (int m1 p1) (int m2 p2)]
  refine (integral_congr_ae (vp.mono fun i hi => ?_)).trans (by simp : ∫ _, (1:ℝ) ∂μ = 1)
  have : 0 < p.V i := hi
  field_simp
  ring
end law

end SparseLaw.Slightly
