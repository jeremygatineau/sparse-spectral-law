module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # Zeros, smoothed zeros and the regularized logarithm

For a matrix pencil K_w = K - l w let Λ(w) = ½ ∑ log(1+κ²/s_j(K_w)²), let μ be the measure with density
(2π)⁻¹ Δ ½ log det(K_w* K_w+κ²) ≥ 0, and let Z be the zeros of det K_w. Then log|det K_w| = ½ log det(K_w* K_w+κ²) - Λ,
so Z = μ - (2π)⁻¹ Δ Λ as distributions (`Girko`), with Λ ≥ 0 and μ ≥ 0. `BoundedInLaw` is tightness of a sequence of
real random variables. -/

open MeasureTheory Filter Topology Metric
open scoped Real Laplacian
noncomputable section
namespace SparseLaw.Eigen

open scoped ContDiff in
/-- Test functions: smooth with compact support. -/
structure Test (f : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

/-- The zeros `Z`, the smoothed zeros `μ` and the regularized logarithm `Λ` satisfy Z = μ - (2π)⁻¹ Δ Λ in the sense
of distributions. -/
structure Girko (Z : Multiset ℂ) (μ : Measure ℂ) (Λ : ℂ → ℝ) : Prop where
  nonneg : ∀ w, 0 ≤ Λ w
  integrable : LocallyIntegrable Λ
  finite : ∀ R, μ (closedBall 0 R) < ⊤
  green : ∀ f : ℂ → ℝ, Test f → (Z.map f).sum = ∫ w, f w ∂μ-(2*π)⁻¹*∫ w, Λ w*(Δ f) w

/-- Tightness of a sequence of real random variables, each on its own probability space. -/
def BoundedInLaw {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (X : ∀ n, Ω n → ℝ) : Prop :=
  ∀ ε > 0, ∃ C, ∀ᶠ n in atTop, (P n).real {ω | C < |X n ω|} ≤ ε

end SparseLaw.Eigen
