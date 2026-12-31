module

public import SparseLaw.Slope.TaylorLawFull

@[expose] public section


/-! # Scaled coefficients and inside derivatives at the critical corner

The Taylor expansion here is that of the selected law on the full
window. The only input from spectral convergence is the weak limit.
-/
open MeasureTheory Filter Topology Set Asymptotics
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly
open SpectralEdge Slope.LogInsert.Nodes

variable {μ : ℝ≥0 → Measure ℂ} [∀ d, IsProbabilityMeasure (μ d)]
  (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d))
include hμ

theorem coefficient_limit (j : ℕ) :
    Tendsto (scaled j) (𝓝[>] 1)
      (𝓝 (iteratedDerivWithin j G (Ici 0) 0 / j.factorial)) :=
  scaled_limit hμ (full_series hμ) j

theorem critical_derivatives :
    iteratedDerivWithin 1 G (Ici 0) 0 = 1 ∧
    iteratedDerivWithin 2 G (Ici 0) 0 = 3 ∧
    iteratedDerivWithin 3 G (Ici 0) 0 = -45 := by
  have a := tendsto_nhds_unique (coefficient_limit hμ 1) scaled_one
  have b := tendsto_nhds_unique (coefficient_limit hμ 2) scaled_two
  have c := tendsto_nhds_unique (coefficient_limit hμ 3) scaled_three
  norm_num [Nat.factorial] at a b c ⊢
  exact ⟨a,by linarith only [b],by linarith only [c]⟩

theorem critical_expansion :
    (fun x => G x - (x + 3/2*x^2 - 15/2*x^3)) =O[𝓝[>] 0] fun x => x^4 :=
  critical_cubic hμ (full_series hμ)

theorem critical_uniform {K : Set ℝ} (hK : IsCompact K) (hk : K ⊆ Ici 0) (j : ℕ) :
    TendstoUniformlyOn (fun d x => iteratedDerivWithin j (fun y => radialWindow μ (d,y)) (Ici 0) x)
      (iteratedDerivWithin j G (Ici 0)) (𝓝[>] 1) K :=
  uniform_derivatives (full_series hμ) hK hk j

end SparseLaw.Slightly
