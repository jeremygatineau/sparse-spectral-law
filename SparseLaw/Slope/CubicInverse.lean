module

public import SparseLaw.Slope.CubicEnds
public import SparseLaw.Slope.AxisDrift
public import SparseLaw.Slope.CubicRestore
public import SparseLaw.Slightly.Profile

@[expose] public section


/-! # The critical signed inverse, with no moment or regularity assumption -/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Cubic
open Slightly
variable {a : ℝ} {ν : Measure ℝ≥0∞} [IsProbabilityMeasure ν]

theorem axes (F : Fixed a ν) : (data a ν).Axes (2/3) (4/3) := by
  have l : ∀ᵐ z ∂ν.prod expo, 0 < z.1.toReal :=
    (Measure.quasiMeasurePreserving_fst.ae F.tame.ne).mono fun _ h => ENNReal.toReal_pos h.1 h.2
  have f {A : Set Residual} (m : MeasurableSet A) {B D : Set Sample}
      (i : left a ⁻¹' A =ᵐ[ν.prod expo] B) (j : right a ⁻¹' A =ᵐ[ν.prod expo] D) :
      (data a ν).μ.real A = 2/3*((ν.prod expo B).toReal + (ν.prod expo D).toReal) := by
    rw [Measure.real]
    change ((ENNReal.ofReal (2/3) • Cubic.pair a ν) A).toReal = _
    rw [Cubic.pair,smul_apply,smul_eq_mul,add_apply,Measure.map_apply (ml a) m,
      Measure.map_apply (mr a) m,measure_congr i,measure_congr j,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num),ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  constructor
  · rw [f (B := ∅) (D := univ) Skipped.same_meas
      (l.mono fun z h => by simp [Skipped.sameZero,left,h.ne'])
      (.of_forall fun z => by simp [Skipped.sameZero,right])]
    simp
  · rw [f (B := univ) (D := ∅) Skipped.other_meas
      (.of_forall fun z => by simp [Skipped.otherZero,left])
      (l.mono fun z h => by simp [Skipped.otherZero,right,h.ne'])]
    simp
  · rw [f (B := univ) (D := univ) MeasurableSet.univ
      (.of_forall fun z => by simp) (.of_forall fun z => by simp)]
    norm_num
  norm_num

theorem drift_weight (F : Fixed a ν) :
    ∃ D : (data a ν).branch.Drift, D.W = gauge := by
  obtain ⟨D,e,_⟩ := (axes F).drift (M := 2) (by norm_num)
  exact ⟨D,e⟩

theorem drift (F : Fixed a ν) : Nonempty (data a ν).branch.Drift :=
  (drift_weight F).nonempty

/-- The full critical fixed equation suffices, including at a = 0. -/
theorem fixed_inverse (F : Fixed a ν) :
    ∃ C > (0:ℝ), ∀ γ ∈ Icc (0:ℝ) 1, ∀ y : C1,
      ∃! f : C1, (data a ν).branch.system γ f = y ∧ ‖f‖ ≤ C*‖y‖ := by
  obtain ⟨D⟩ := drift F
  obtain ⟨B⟩ := opposite F
  exact Branch.signed_inverse _ D (harmonic F) B

def operator {x : ℝ} (hx : 0 < x) :=
  letI := (fix_fixed hx).prob
  (data (x-1) (fix (x-1))).branch

/-- At every x > 0, including x = 1 where the multiplier is constant. -/
theorem inverse {x : ℝ} (hx : 0 < x) :
    ∃ C > (0:ℝ), ∀ γ ∈ Icc (0:ℝ) 1, ∀ y : C1,
      ∃! f : C1, (operator hx).system γ f = y ∧ ‖f‖ ≤ C*‖y‖ := by
  let _ := (fix_fixed hx).prob
  exact fixed_inverse (fix_fixed hx)

end SparseLaw.Slope.LogInsert.Cubic
