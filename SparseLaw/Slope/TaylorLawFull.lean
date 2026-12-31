module

public import SparseLaw.Slope.TaylorLawWindow
public import SparseLaw.Slope.BoundaryWindow

@[expose] public section


/-! # Uniform radial Taylor expansion on the full window -/
open MeasureTheory Set Real Filter Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Nodes
open Slightly SpectralEdge RadialTaylor

variable {μ : ℝ≥0 → Measure ℂ} [∀ d, IsProbabilityMeasure (μ d)]
  (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d))
include hμ

theorem full_series :
    Expansions (radialWindow μ) (coefficients (radialWindow μ)) :=
  window_series hμ (ConditionalJet.edge_bounds hμ)

theorem full_expansion (r : ℕ) {K : Set (ℝ × ℝ)} (c : IsCompact K) (p : K ⊆ window) :
    (∀ i : ℕ, ∃ M : ℝ, ∀ y ∈ K, |coefficients (radialWindow μ) y i| ≤ M) ∧
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ y ∈ K, ∀ t : ℝ, |t| < δ → move y t ∈ window →
      error (radialWindow μ) r y t ≤ C * |t|^(r+1) :=
  window_expansion hμ (ConditionalJet.edge_bounds hμ) r c p

theorem full_joint (i : ℕ) :
    ContinuousOn (fun z => iteratedDerivWithin i (fun x => radialWindow μ (z.1,x)) (Ici 0) z.2)
      window := (full_series hμ).joint i

end SparseLaw.Slope.LogInsert.Nodes
