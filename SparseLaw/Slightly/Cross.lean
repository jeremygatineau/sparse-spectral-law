module

public import SparseLaw.Slightly.Equation
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The mean of XX'/(1+XX') as an integral of products

For x, y > 0

  xy/(1+xy) = ∫_{r>0} x exp(-r x) exp(-r/y) dr,

so for two independent copies X, X' the mean of XX'/(1+XX') is an integral over r of E[X exp(-r X)] E
exp(-r/X) (`cross_fubini`). For 0 < γ ≤ 1 the two factors are at most r^(γ-1) E X^γ and r^(-γ) E X^γ
(`slo_le`, `phi_moment`). -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace SparseLaw.Slightly
open Stationary

/-- E[X exp(-r X)]. -/
def slo {α : Type*} [MeasurableSpace α] (m : Measure α) (X : α → ℝ) (r : ℝ) : ℝ :=
    ∫ i, X i * Real.exp (-(r*X i)) ∂m

private lemma edge_int {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun r => x*Real.exp (-(r*x))*Real.exp (-(r/y))) (Ioi 0) ∧
      ∫ r in Ioi 0, x*Real.exp (-(r*x))*Real.exp (-(r/y)) = x*y/(1+x*y) := by
  have n : -(x+1/y) < 0 := by have : 0 < x+1/y := by positivity
                              linarith
  have e : (fun r => x*Real.exp (-(r*x))*Real.exp (-(r/y))) = fun r => x*Real.exp (-(x+1/y)*r) := by
    funext r; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [e]
  refine ⟨(integrableOn_exp_mul_Ioi n 0).const_mul x, ?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi n, mul_zero, Real.exp_zero]
  field_simp
  ring

/-- **The mean over two independent copies as an integral of products.** -/
theorem cross_fubini {α : Type*} [MeasurableSpace α] {m : Measure α} [IsFiniteMeasure m] {X : α → ℝ}
    (mX : AEMeasurable X m)
    (hX : ∀ᵐ i ∂m, 0 < X i) : ∫ r in Ioi 0, slo m X r * phi m X r =
        ∫ z, X z.1*X z.2/(1+X z.1*X z.2) ∂m.prod m := by
  let f : ℝ → α × α → ℝ := fun r z => X z.1*Real.exp (-(r*X z.1))*Real.exp (-(r/X z.2))
  have pos : ∀ᵐ z ∂m.prod m, 0 < X z.1 ∧ 0 < X z.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hX).and (Measure.quasiMeasurePreserving_snd.ae hX)
  have m1 : AEMeasurable (fun z : α × α => X z.1) (m.prod m) :=
      mX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have m2 : AEMeasurable (fun z : α × α => X z.2) (m.prod m) :=
      mX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have q : QuasiMeasurePreserving Prod.snd ((volume.restrict (Ioi (0:ℝ))).prod (m.prod m)) (m.prod m) :=
    Measure.quasiMeasurePreserving_snd
  have n1 : AEMeasurable (fun w : ℝ × (α × α) => X w.2.1) ((volume.restrict (Ioi (0:ℝ))).prod (m.prod m)) :=
      m1.comp_quasiMeasurePreserving q
  have n2 : AEMeasurable (fun w : ℝ × (α × α) => X w.2.2) ((volume.restrict (Ioi (0:ℝ))).prod (m.prod m)) :=
      m2.comp_quasiMeasurePreserving q
  have n0 : AEMeasurable (fun w : ℝ × (α × α) => w.1) ((volume.restrict (Ioi (0:ℝ))).prod (m.prod m)) :=
      measurable_fst.aemeasurable
  have mf : AEStronglyMeasurable (fun w : ℝ × (α × α) => f w.1 w.2)
      ((volume.restrict (Ioi (0:ℝ))).prod (m.prod m)) :=
    ((n1.mul (n0.mul n1).neg.exp).mul (n0.div n2).neg.exp).aestronglyMeasurable
  have v : ∀ᵐ z ∂m.prod m, ∫ r in Ioi 0, ‖f r z‖ = X z.1*X z.2/(1+X z.1*X z.2) := pos.mono fun z ⟨a, b⟩ => by
    rw [← (edge_int a b).2]
    refine integral_congr_ae (.of_forall fun r => ?_)
    exact Real.norm_of_nonneg (by positivity)
  have I : Integrable (fun w : ℝ × (α × α) => f w.1 w.2) ((volume.restrict (Ioi (0:ℝ))).prod (m.prod m)) := by
    refine (integrable_prod_iff' mf).2 ⟨pos.mono fun z ⟨a, b⟩ => (edge_int a b).1, ?_⟩
    refine (Integrable.of_bound (C := 1)
      ((m1.mul m2).div (aemeasurable_const.add (m1.mul m2))).aestronglyMeasurable
      (pos.mono fun z ⟨a, b⟩ => ?_)).congr (v.mono fun z h => h.symm)
    have : 0 < X z.1*X z.2 := mul_pos a b
    change ‖X z.1*X z.2/(1+X z.1*X z.2)‖ ≤ 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  calc ∫ r in Ioi 0, slo m X r * phi m X r = ∫ r in Ioi 0, (∫ z, f r z ∂m.prod m) :=
        integral_congr_ae (.of_forall fun r =>
          (integral_prod_mul (fun i => X i*Real.exp (-(r*X i))) fun i => Real.exp (-(r/X i))).symm)
    _ = ∫ z, (∫ r in Ioi 0, f r z) ∂m.prod m := integral_integral_swap I
    _ = _ := integral_congr_ae (pos.mono fun z ⟨a, b⟩ => (edge_int a b).2)

/-! ### Bounds by moments -/

private lemma pow_exp {y a : ℝ} (hy : 0 < y) (h0 : 0 ≤ a) (h1 : a ≤ 1) : y^a * Real.exp (-y) ≤ 1 := by
  have : y^a ≤ Real.exp y := by
    have e := Real.add_one_le_exp y
    rcases le_total y 1 with h | h
    · exact (Real.rpow_le_one hy.le h h0).trans (by linarith)
    · exact (Real.rpow_le_rpow_of_exponent_le h h1).trans (by rw [Real.rpow_one]; linarith)
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_one_of_le₀ this (Real.exp_pos y).le

section one
variable {α : Type*} [MeasurableSpace α] {m : Measure α} {X : α → ℝ}
  (hX : ∀ᵐ i ∂m, 0 < X i) {γ r : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) (hr : 0 < r)
      (iX : Integrable (fun i => X i^γ) m)
include hX h0 h1 hr iX

lemma slo_le : 0 ≤ slo m X r ∧ slo m X r ≤ r^(γ-1) * ∫ i, X i^γ ∂m := by
  refine ⟨integral_nonneg_of_ae (hX.mono fun i hi => mul_nonneg (le_of_lt hi) (Real.exp_pos _).le), ?_⟩
  rw [slo, ← integral_const_mul]
  refine integral_mono_of_nonneg (hX.mono fun i hi => mul_nonneg (le_of_lt hi) (Real.exp_pos _).le)
      (iX.const_mul _) (hX.mono fun i hi => ?_)
  have b := pow_exp (mul_pos hr hi) (sub_nonneg.2 h1) (by linarith : 1-γ ≤ 1)
  have e : X i = r^(γ-1)*X i^γ*(r*X i)^(1-γ) := by
    rw [Real.mul_rpow hr.le (le_of_lt hi), mul_mul_mul_comm, ← Real.rpow_add hr, ← Real.rpow_add hi]
    simp
  change X i * Real.exp (-(r*X i)) ≤ r^(γ-1)*X i^γ
  calc X i * Real.exp (-(r*X i)) = r^(γ-1)*X i^γ*((r*X i)^(1-γ)*Real.exp (-(r*X i))) := by
          nth_rewrite 1 [e]; ring
    _ ≤ r^(γ-1)*X i^γ*1 :=
        mul_le_mul_of_nonneg_left b (mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt hi) _))
    _ = _ := mul_one _

lemma phi_moment : 0 ≤ phi m X r ∧ phi m X r ≤ r^(-γ) * ∫ i, X i^γ ∂m := by
  refine ⟨integral_nonneg fun i => (Real.exp_pos _).le, ?_⟩
  rw [phi, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun i => (Real.exp_pos _).le) (iX.const_mul _)
      (hX.mono fun i hi => ?_)
  have b := pow_exp (div_pos hr hi) h0.le h1
  change Real.exp (-(r/X i)) ≤ r^(-γ)*X i^γ
  rw [Real.div_rpow hr.le (le_of_lt hi)] at b
  have p := Real.rpow_pos_of_pos hr γ
  have p' := Real.rpow_pos_of_pos hi γ
  rw [Real.rpow_neg hr.le, inv_mul_eq_div, le_div_iff₀ p]
  rw [div_mul_eq_mul_div, div_le_iff₀ p', one_mul] at b
  linarith

end one
end SparseLaw.Slightly
