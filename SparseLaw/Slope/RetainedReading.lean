module

public import SparseLaw.Slope.PoissonNear

@[expose] public section


/-! # Uniform readings with the empty pair removed

The relative comparisons preserve zeros. Extending a reading by zero
on the empty pair therefore leaves its bound and modulus unchanged.
-/
open MeasureTheory Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert
open PoissonLaw Survival
namespace Rel
lemma same_zero {e x y : ℝ} (i : Rel e x y) : x = 0 ↔ y = 0 := by
  constructor
  · intro h
    exact le_antisymm (by simpa [h] using i.down) i.y0
  intro h
  exact le_antisymm (by simpa [h] using i.up) i.x0
end Rel

namespace Skipped.Reading
variable {A B : ℝ} (k : Reading A B) (P : Skipped)

def occupied : Set Residual := {((0:ℝ),0)}ᶜ ×ˢ (univ : Set ℝ)
lemma occupied_meas : MeasurableSet occupied :=
  (measurableSet_singleton _).compl.prod MeasurableSet.univ

def keep := occupied.indicator (k.run P)
lemma keep_meas : Measurable (k.keep P) := (k.measurable _).indicator occupied_meas
lemma keep_bound (z : Residual) (i : 0 ≤ z.1.1) (j : 0 ≤ z.1.2) :
    |k.keep P z| ≤ B := by
  by_cases h : z ∈ occupied
  · rw [keep,indicator_of_mem h]
    exact (k.bound _ _ i j).trans k.le
  rw [keep,indicator_of_notMem h,abs_zero]
  exact k.nn.trans k.le

lemma keep_change {P R : Skipped} {e : ℝ} {z y : Residual} (h : Match P R e z y) :
    |k.keep P z-k.keep R y| ≤ B*e := by
  have v : z ∈ occupied ↔ y ∈ occupied := by
    simp only [occupied,mem_prod,mem_compl_iff,mem_singleton_iff,mem_univ,and_true,
      Prod.ext_iff,h.same.same_zero,h.cross.same_zero]
  by_cases i : z ∈ occupied
  · rw [keep,keep,indicator_of_mem i,indicator_of_mem (v.mp i)]
    exact k.change h
  rw [keep,keep,indicator_of_notMem i,indicator_of_notMem (not_imp_not.mpr v.mpr i),sub_self,abs_zero]
  exact mul_nonneg (k.nn.trans k.le) h.pos

variable (L : Lists) (m : RealLaw)
def atLength (z : ℝ × ℝ) := ∫ y, k.keep P (z,y) ∂m.law

lemma keep_int (z : ℝ × ℝ) (s : 0 ≤ z.1) (t : 0 ≤ z.2) :
    Integrable (fun y => k.keep P (z,y)) m.law :=
  .of_bound ((k.keep_meas P).comp measurable_prodMk_left).aestronglyMeasurable B
    (.of_forall fun _ => k.keep_bound _ _ s t)

lemma length_meas : Measurable (k.atLength P m) :=
  (k.keep_meas P).stronglyMeasurable.integral_prod_right'.measurable

lemma length_bound (z : ℝ × ℝ) (s : 0 ≤ z.1) (t : 0 ≤ z.2) : |k.atLength P m z| ≤ B :=
  (norm_integral_le_of_norm_le_const (μ := m.law) (f := fun y => k.keep P (z,y))
    (C := B) (.of_forall fun _ => k.keep_bound _ _ s t)).trans_eq (by simp)

lemma length_int : Integrable (k.atLength P m) L.pair :=
  .of_bound (k.length_meas P m).aestronglyMeasurable B
    (L.pair_nn.mono fun _ h => k.length_bound _ _ _ h.1 h.2)

def full (L : Lists) := ∫ z, k.atLength L.data L.gain z ∂L.pair

lemma full_bound : |k.full L| ≤ B :=
  (norm_integral_le_of_norm_le_const (μ := L.pair) (f := k.atLength L.data L.gain)
    (C := B) (L.pair_nn.mono fun _ h => k.length_bound _ _ _ h.1 h.2)).trans_eq (by simp)

theorem eval_full : (∫ z, k.run L.data z ∂L.data.μ) = L.scale*k.full L := by
  have i : Integrable (k.keep L.data) (L.pair.prod L.gain.law) :=
    .of_bound (k.keep_meas L.data).aestronglyMeasurable B
      ((Measure.quasiMeasurePreserving_fst.ae L.pair_nn).mono fun _ h => k.keep_bound _ _ h.1 h.2)
  change (∫ z, k.run L.data z ∂(ENNReal.ofReal L.scale •
    (L.pair.restrict {((0:ℝ),0)}ᶜ).prod L.gain.law)) = _
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal L.sp.le,
    Measure.restrict_prod_eq_prod_univ]
  change L.scale * (∫ x in occupied, k.run L.data x ∂L.pair.prod L.gain.law) = _
  rw [← integral_indicator occupied_meas]
  change L.scale * (∫ x, k.keep L.data x ∂L.pair.prod L.gain.law) = _
  rw [integral_prod _ i]
  rfl

end Skipped.Reading
end SparseLaw.Slope.LogInsert
