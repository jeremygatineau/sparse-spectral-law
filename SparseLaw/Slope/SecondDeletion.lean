module

public import SparseLaw.Slope.PoissonSecant

@[expose] public section


/-! # A second Poisson deletion controls the change of residual pairs

A bounded reading costs at most its range for each of the two lists.
The change of input law is multiplied by the active mass and by both
segment parameters. No coupling of residual lists is required.
-/
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert
open PoissonLaw Survival
local notation "E" => ENNReal.ofReal

lemma blend_integral (a c : RealLaw) (u : UnitSeg) {f : ℝ → ℝ}
    (i : Integrable f a.law) (j : Integrable f c.law) :
    (∫ y, f y ∂(blend a c u).law) =
      (1-u)*(∫ y, f y ∂a.law)+u*(∫ y, f y ∂c.law) := by
  change (∫ y, f y ∂(E (1-u) • a.law + E u • c.law)) = _
  rw [integral_add_measure (i.smul_measure ENNReal.ofReal_ne_top)
    (j.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr u.2.2),ENNReal.toReal_ofReal u.2.1,
    smul_eq_mul,smul_eq_mul]

namespace Segment
variable {d : ℝ≥0} {K s : ℝ} {F : Point → ℝ} {a c y z : RealLaw}

lemma pair_test (d : ℝ≥0) (R : Measure Point) [IsProbabilityMeasure R]
    (m : Measurable F) (h : ∀ v, |F v| ≤ K) :
    Measurable (pairTest d R F) ∧ ∀ x, |pairTest d R F x| ≤ 2*K := by
  constructor
  · exact (show Measurable (fun w : ℝ × Point =>
      F (w.2.2,V d w.2.1 w.1)+F (V d w.2.1 w.1,w.2.2)) by
        unfold V; fun_prop).stronglyMeasurable.integral_prod_right'.measurable
  intro x
  unfold pairTest
  rw [two_mul,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C := K+K)
    (.of_forall fun _ => (norm_add_le _ _).trans (add_le_add (h _) (h _)))).trans_eq (by simp)

lemma replace_one {f : ℝ → ℝ} {t : UnitSeg}
    (A : Split s a y) (B : Split s c (blend y z t)) (u : UnitSeg)
    (m : Measurable f) (h : ∀ x, |f x| ≤ 2*K) :
    |(∫ x, f x ∂(blend a c u).law) - ∫ x, f x ∂a.law| ≤ 4*s*t*u*K := by
  have i (ρ : RealLaw) : Integrable f ρ.law :=
    .of_bound m.aestronglyMeasurable _ (.of_forall h)
  have r (ρ : RealLaw) : |∫ x, f x ∂ρ.law| ≤ 2*K :=
    (norm_integral_le_of_norm_le_const (μ := ρ.law) (f := f) (C := 2*K)
      (.of_forall h)).trans_eq (by simp)
  rw [blend_integral _ _ _ (i a) (i c),split_test A m h,split_test B m h,
    blend_integral _ _ _ (i y) (i z)]
  have e (x v w : ℝ) :
      (1-u)*((1-s)*x+s*v)+u*((1-s)*x+s*((1-t)*v+t*w))-((1-s)*x+s*v) =
        s*t*u*(w-v) := by ring
  rw [e,abs_mul,abs_of_nonneg (mul_nonneg (mul_nonneg A.pos.le t.2.1) u.2.1)]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (r z) (r y)))
    (mul_nonneg (mul_nonneg A.pos.le t.2.1) u.2.1)).trans_eq (by ring)

theorem replacement (d : ℝ≥0) {t : UnitSeg} (A : Split s a y)
    (B : Split s c (blend y z t)) (u : UnitSeg)
    (m : Measurable F) (h : ∀ v, |F v| ≤ K) :
    |(∫ v, F v ∂inputPair d 0 (blend a c u)) - ∫ v, F v ∂inputPair d 0 a| ≤
      4*d*s*t*u*K := by
  obtain ⟨b,l⟩ := pair_test d (R d a (blend a c u)) m h
  rw [pair_change d a _ m h,abs_mul,abs_of_nonneg d.coe_nonneg]
  exact (mul_le_mul_of_nonneg_left (replace_one A B u b l) d.coe_nonneg).trans_eq (by ring)

end Segment
end SparseLaw.Slope.LogInsert
