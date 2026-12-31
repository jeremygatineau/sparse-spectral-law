module

public import SparseLaw.Slope.Secant
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


/-! # A modulus for radial secants at a common base point -/
noncomputable section
namespace SparseLaw.Slope
open scoped NNReal

/-- The constant `c` allows the price neighborhood to be smaller
than the comparison scale. There is no positive lower cutoff for
the price increments, the widths, or their difference. -/
def Control (d : ℝ≥0) (l u v₀ c C α : ℝ) : Prop :=
  ∀ {δ q t r v w : ℝ}, 0 < δ → δ ≤ 1 →
    q ∈ Set.Icc l u → t ∈ Set.Icc l u → r ∈ Set.Icc l u →
    v ∈ Set.Ioc 0 v₀ → w ∈ Set.Ioc 0 v₀ → t ≠ q → r ≠ q →
    |t-q| ≤ c*δ → |r-q| ≤ c*δ → |v-w| ≤ c*δ →
    |radialSec d q t v - radialSec d q r w| ≤ C*δ^α

end SparseLaw.Slope
