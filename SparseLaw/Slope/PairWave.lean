module

public import SparseLaw.Slope.AverageInverse
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section


/-! # Inserting one child along a segment of two Poisson input laws

The derivative of the exponent distinguishes a child in either list.
Integration in the segment parameter is done before testing the measure.
The two positive sides of the resulting identity both have mass 1+2d.
-/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
open PoissonLaw Survival
namespace Segment

abbrev Point := ℝ × ℝ
abbrev Dual := StrongDual ℝ Point

variable (d : ℝ≥0) (a c : RealLaw)
def R := (pairs d a c ∘ₖ Kernel.const Unit (volume : Measure UnitSeg)) ()

instance : IsProbabilityMeasure (R d a c) := by unfold R; infer_instance

def move (i : Bool) (x : ℝ) : Point :=
  if i then (x/d,0) else (0,x/d)

lemma m_move (i : Bool) : Measurable (move d i) := by unfold move; cases i <;> simp <;> fun_prop

def D (m : RealLaw) (P : Measure Point) :=
  P ∗ (m.law.map (move d true) + m.law.map (move d false))

instance (m : RealLaw) (P : Measure Point) [IsFiniteMeasure P] : IsFiniteMeasure (D d m P) := by
  unfold D
  infer_instance

instance input_prob : IsProbabilityMeasure (inputPair d 0 a) := by unfold inputPair; infer_instance

instance scaled_finite (m : RealLaw) (P : Measure Point) [IsFiniteMeasure P] :
    IsFiniteMeasure ((d:ℝ≥0∞) • D d m P) := by
  constructor
  rw [smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)

def w (L : Dual) := charFun a.law (L (1,0)/d) + charFun a.law (L (0,1)/d)
def exponent (L : Dual) := (d:ℝ) * (w d a L - 2)

lemma dual_int {μ : Measure Point} [IsFiniteMeasure μ] (L : Dual) :
    Integrable (fun x => Complex.exp (L x * Complex.I)) μ :=
  .of_bound (by fun_prop) 1 (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

lemma dual_add (P Q : Measure Point) [IsFiniteMeasure P] [IsFiniteMeasure Q] (L : Dual) :
    charFunDual (P+Q) L = charFunDual P L + charFunDual Q L :=
  integral_add_measure (dual_int L) (dual_int L)

lemma wave_move (L : Dual) (i : Bool) :
    charFunDual (a.law.map (move d i)) L =
      charFun a.law (L (if i then (1,0) else (0,1))/d) := by
  rw [charFunDual_apply,integral_map (m_move _ _).aemeasurable (by fun_prop),charFun_apply]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  have e : move d i x = (x/d) • (if i then ((1,0) : Point) else (0,1)) := by
    cases i <;> simp [move]
  dsimp only
  rw [e,map_smul,smul_eq_mul,Real.inner_apply]
  congr 3
  ring

lemma wave_D (P : Measure Point) [IsFiniteMeasure P] (L : Dual) :
    charFunDual (D d a P) L = charFunDual P L * w d a L := by
  rw [D,charFunDual_conv,dual_add,wave_move,wave_move]
  rfl

lemma wave_axis {μ : Measure ℝ} (L : StrongDual ℝ ℝ) :
    charFunDual μ L = charFun μ (L 1) := by
  rw [charFunDual_apply,charFun_apply]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  have p : L x = x * L 1 := by simpa using L.map_smul x (1:ℝ)
  dsimp only
  rw [p,Real.inner_apply]

lemma wave_inputs (L : Dual) :
    charFunDual (inputPair d 0 a) L = Complex.exp (exponent d a L) := by
  rw [inputPair,charFunDual_prod,wave_axis,wave_axis]
  change charFun (compound d d 0 a).law (L (1,0)) *
    charFun (compound d d 0 a).law (L (0,1)) = _
  simp only [compound_wave,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,
    ← Complex.exp_add,exponent,w]
  congr 1
  ring

lemma wave_blend (u : UnitSeg) (t : ℝ) :
    charFun (blend a c u).law t = (1-(u:ℝ):ℂ)*charFun a.law t + (u:ℝ)*charFun c.law t := by
  have i (m : RealLaw) : Integrable (fun x : ℝ => Complex.exp (↑(@inner ℝ ℝ _ x t) * Complex.I)) m.law :=
    .of_bound (by fun_prop) 1 (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  unfold blend
  dsimp
  rw [charFun_apply,integral_add_measure ((i a).smul_measure ENNReal.ofReal_ne_top)
    ((i c).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr u.2.2),ENNReal.toReal_ofReal u.2.1,
    Complex.real_smul,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
  rfl

lemma exponent_blend (u : UnitSeg) (L : Dual) :
    exponent d (blend a c u) L = exponent d a L + (u:ℝ)*(exponent d c L-exponent d a L) := by
  simp only [exponent,w,wave_blend]
  ring

lemma wave_R (L : Dual) :
    charFunDual (R d a c) L = ∫ u : ℝ in (0:ℝ)..1,
      Complex.exp (exponent d a L+u*(exponent d c L-exponent d a L)) := by
  let f := fun u : ℝ => Complex.exp (exponent d a L+u*(exponent d c L-exponent d a L))
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  have e := unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe f
  rw [← e,charFunDual_apply,R,Kernel.integral_comp (dual_int L),Kernel.const_apply]
  exact integral_congr_ae (.of_forall fun u =>
    (wave_inputs d (blend a c u) L).trans (congrArg Complex.exp (exponent_blend d a c u L)))

lemma exp_integral (A B : ℂ) :
    (∫ u : ℝ in (0:ℝ)..1, Complex.exp (A+u*(B-A))) * (B-A) = Complex.exp B - Complex.exp A := by
  let f := fun u : ℝ => Complex.exp (A+u*(B-A))
  have df (u : ℝ) : HasDerivAt f (f u * (B-A)) u := by
    simpa [f] using (((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (B-A)).const_add A).cexp
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (f := f) (f' := fun u => f u*(B-A)) (fun x _ => df x)
    (Continuous.intervalIntegrable (by unfold f; fun_prop) _ _)
  rw [intervalIntegral.integral_mul_const] at e
  simpa [f] using e

lemma wave_total (m : RealLaw) (P : Measure Point) [IsFiniteMeasure P] (L : Dual) :
    charFunDual (P + (d:ℝ≥0∞) • D d m (R d a c)) L =
      charFunDual P L + (d:ℝ)*(charFunDual (R d a c) L * w d m L) := by
  rw [dual_add,← wave_D,charFunDual_apply (μ := _ • _),integral_smul_measure,
    ENNReal.coe_toReal,Complex.real_smul]
  rfl

/-- Along a segment the same average of the two residual sums appears
on both sides, with a single child from a different endpoint. -/
theorem insertion :
    inputPair d 0 c + (d:ℝ≥0∞) • D d a (R d a c) =
    inputPair d 0 a + (d:ℝ≥0∞) • D d c (R d a c) := by
  apply Measure.ext_of_charFunDual
  ext1 L
  rw [wave_total,wave_total,wave_inputs,wave_inputs]
  have e := exp_integral (exponent d a L) (exponent d c L)
  rw [← wave_R] at e
  unfold exponent at *
  linear_combination -e

end Segment
end SparseLaw.Slope.LogInsert
