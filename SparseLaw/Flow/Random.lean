module

public import SparseLaw.Flow.AtomLimit

@[expose] public section


/-! # Random markings do not increase the largest throughput

The slope inequality for random flows gives the same bound as for edge rules. -/
open MeasureTheory
open scoped NNReal
noncomputable section
namespace SparseLaw.Flow
open Stationary.Tree SpectralEdge

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {d : ℝ≥0} {W : Ω → Star} {P : Ω → ℝ} {f g : Ω → ℕ → ℝ}

/-- A random flow satisfying mass transport cannot exceed the measurable optimum. -/
theorem RandomFlow.throughput_le (F : RandomFlow d ρ W P f g) (hd : 1 < (d:ℝ))
    {μ : Measure ℂ} [IsProbabilityMeasure μ] (hw : ModelEdge.Weak d μ) :
    (∫ ω, P ω ∂ρ) ≤ 1 - μ.real {0} := by
  exact le_sub_comm.mp (atom_le_of_compare hd hw (F.compare hd))

end SparseLaw.Flow
