module

public import SparseLaw.Slope.CubicSegment

@[expose] public section


/-! # Derivative and exact quadratic remainder in every completed norm -/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Cubic
open Slightly Weak
variable (a : ℝ) (n : ℕ) {μ ν : Measure ℝ≥0∞}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem quadratic (h : Tame μ) (j : Tame ν) {t : ℝ} (p : t ∈ Icc (0:ℝ) 1) :
    let D := ((data a μ).transport n).adjoint (input n ν-input n μ)
    let U := input n (output a μ)
    input n (output a (between μ ν t)) =
      U + t • D + t^2 • (input n (output a ν)-U-D) := by
  let _ := between_prob μ ν p
  apply Weak.ext
  intro f
  simp only [map_add,map_sub (eval f),map_smul,smul_eq_mul]
  rw [direction a j h h,output_eval a h,output_eval a j,
    output_eval a (between_tame h j t),bilinear a _ h j (between_tame h j t) p,
    exchange a _ μ (between μ ν t),exchange a _ ν (between μ ν t),
    bilinear a _ h j h p,bilinear a _ h j j p,exchange a _ μ ν]
  ring

theorem derivative (h : Tame μ) (j : Tame ν) :
    HasDerivWithinAt (fun t => input n (output a (between μ ν t)))
      (((data a μ).transport n).adjoint (input n ν-input n μ)) (Icc (0:ℝ) 1) 0 := by
  let D := ((data a μ).transport n).adjoint (input n ν-input n μ)
  let U := input n (output a μ)
  let V := input n (output a ν)-U-D
  have t : HasDerivAt (fun x : ℝ => U + x • D + x^2 • V) D 0 := by
    simpa using! ((((hasDerivAt_id' (0:ℝ)).smul_const D).const_add U).add
      (((hasDerivAt_id' (0:ℝ)).pow 2).smul_const V))
  exact t.hasDerivWithinAt.congr (fun _ p => quadratic a n h j p)
    (quadratic a n h j ⟨le_rfl,zero_le_one⟩)

end SparseLaw.Slope.LogInsert.Cubic
