module

public import SparseLaw.Slope.CubicInsertion

@[expose] public section


/-! # The primitive adjoint for the actual binary update

With the residual input fixed in law, replacing an input gives
twice the corresponding change in the symmetric bilinear form.
The reference input cancels between equal masses.
-/
open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Cubic
open Slightly
variable (a : ℝ) (f : C1) {μ ν κ : Measure ℝ≥0∞}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]

def inserted (a : ℝ) (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] (f : C1)
    (u : ℝ) (z : Sample) :=
  (data a ν).centred f.val u (left a z) + (data a ν).centred f.val u (right a z)

lemma reduce (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] (u : ℝ) :
    Integrable (inserted a ν f u) (ν.prod expo) ∧
      anti ((data a ν).branch.operator f).val u = 2/3 * ∫ z, inserted a ν f u z ∂ν.prod expo := by
  let g := (data a ν).centred f.val u
  have m : Measurable g := (data a ν).centred_meas _ _
  obtain ⟨h,e⟩ := (data a ν).insertion f u
  change Integrable g (ENNReal.ofReal (2/3) • pair a ν) at h
  obtain ⟨l,r⟩ := integrable_add_measure.mp
    ((integrable_smul_measure (by norm_num) ENNReal.ofReal_ne_top).mp h)
  have i := (integrable_map_measure m.aestronglyMeasurable (ml a).aemeasurable).mp l
  have j := (integrable_map_measure m.aestronglyMeasurable (mr a).aemeasurable).mp r
  refine ⟨i.add j,e.trans ?_⟩
  change (∫ z, g z ∂(ENNReal.ofReal (2/3) • pair a ν)) =
    2/3 * ∫ z, g (left a z) + g (right a z) ∂ν.prod expo
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by norm_num),pair,
    integral_add_measure l r,integral_map (ml a).aemeasurable m.aestronglyMeasurable,
    integral_map (mr a).aemeasurable m.aestronglyMeasurable]
  exact congrArg (fun x : ℝ => 2/3*x) (integral_add i j).symm

lemma fixed_input {X : ℝ≥0∞} (x : Live X) (t : Tame ν) :
    Integrable (fun Y => sym a f.val (X,Y)) ν := by
  have d : Tame (Measure.dirac X) := ⟨by simpa using x,integrable_dirac (by simp)⟩
  simpa using (sym_int a f.val d t).prod_right_ae

def atMark (a : ℝ) (ν : Measure ℝ≥0∞) (f : C1) (X : ℝ≥0∞) :=
  ∫ Y, sym a f.val (X,Y) ∂ν

theorem pointwise (t : Tame ν) {X : ℝ≥0∞} (x : Live X) :
    anti ((data a ν).branch.operator f).val (lg X) =
      2*(atMark a ν f X - atMark a ν f 1) := by
  have one : Live 1 := ⟨one_ne_zero,ENNReal.one_ne_top⟩
  obtain ⟨i,h⟩ := reduce a f ν (lg X)
  rw [h,integral_prod _ i,← integral_const_mul,atMark,atMark,← integral_sub
    (fixed_input a f x t) (fixed_input a f one t),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [t.ne] with Y y
  have r : (fun s => inserted a ν f (lg X) (Y,s)) =
      fun s => forms a ν f.val X Y s - forms a ν f.val 1 Y s := by
    funext s
    simp only [inserted,Skipped.centred,forms,show lg 1 = 0 by simp [lg]]
    ring
  obtain ⟨l,v⟩ := forms_mean a ν f.val x y
  obtain ⟨j,w⟩ := forms_mean a ν f.val one y
  rw [r,integral_sub l j,mul_sub,v,w,mul_sub]

lemma averaged (s : Tame μ) (t : Tame ν) :
    (∫ X, anti ((data a ν).branch.operator f).val (lg X) ∂μ) =
      2*(bi a f.val μ ν - atMark a ν f 1) := by
  have h := sym_int a f.val s t
  have i : Integrable (atMark a ν f) μ := h.integral_prod_left
  rw [integral_congr_ae (s.ne.mono fun _ l => pointwise a f t l),integral_const_mul,
    integral_sub i (integrable_const _),integral_const,probReal_univ,one_smul,
    bi,integral_prod _ h]
  rfl

theorem adjoint (s : Tame μ) (t : Tame ν) (v : Tame κ) :
    (∫ X, anti ((data a ν).branch.operator f).val (lg X) ∂μ) -
      (∫ X, anti ((data a ν).branch.operator f).val (lg X) ∂κ) =
        2*(bi a f.val μ ν - bi a f.val κ ν) := by
  rw [averaged a f s t,averaged a f v t]
  ring

end SparseLaw.Slope.LogInsert.Cubic
