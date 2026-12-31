module

public import SparseLaw.Slope.PrimitiveInverse

@[expose] public section


/-! # Uniform inverse on the completed log laws near degree one -/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
namespace Skipped
variable (P : Skipped)

def transport (n : ℕ) : P.branch.Acts n :=
  (Classical.choose_spec (powers (n+1))).2 P |>.acts

def Dual (C : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ γ ∈ Icc (0:ℝ) 1, Function.Bijective ((P.transport n).along γ) ∧
    ∀ σ, ‖σ‖ ≤ C n*‖(P.transport n).along γ σ‖

theorem dual {C : ℕ → ℝ} (p : ∀ n, 0 < C n) (h : P.branch.Higher C) :
    P.Dual C := fun n _ g => (P.transport n).inverse (p n) h g

end Skipped
namespace Cubic
open Slightly
variable {a : ℝ} {ν : Measure ℝ≥0∞} [IsProbabilityMeasure ν]

theorem adjoint_inverse (F : Fixed a ν) :
    ∃ ε > (0:ℝ), ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧
      ∀ Q : Skipped, Q.Perturb (data a ν) ε → Q.Dual C := by
  obtain ⟨ε,p,C,j,h⟩ := all_orders F
  exact ⟨ε,p,C,j,fun Q r => Q.dual j (h Q r)⟩

theorem nearby_dual (F : Fixed a ν) :
    ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ ∀ᶠ z in 𝓝 (a,logLaw (mark ν)),
      ∀ (m : Measure ℝ≥0∞) [IsProbabilityMeasure m], (∀ᵐ x ∂(mark m).law, 0 < x) →
        logLaw (mark m) = z.2 → (data z.1 m).Dual C := by
  obtain ⟨C,p,h⟩ := nearby_higher F
  refine ⟨C,p,?_⟩
  filter_upwards [h] with z t m _ a e using (data z.1 m).dual p (t m a e)

end Cubic
end SparseLaw.Slope.LogInsert

namespace SparseLaw.Slope.Survival.SegmentInput
open LogInsert
theorem adjoint_inverse {x : ℝ} (p : 0 < x) :
    ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ ∀ᶠ z in 𝓝 (centre p), ∀ S : SegmentInput,
      S.point = z → (S.lists.average S.hb S.ρ).Dual C := by
  obtain ⟨C,b,h⟩ := higher p
  refine ⟨C,b,?_⟩
  filter_upwards [h] with z t S e using (S.lists.average S.hb S.ρ).dual b (t S e)
end SparseLaw.Slope.Survival.SegmentInput
