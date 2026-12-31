module

public import SparseLaw.Slope.SkippedFactors
public import SparseLaw.Slope.CriticalNeighbourhood

@[expose] public section


/-! # One neighbourhood for every bounded derivative norm

The constants may depend on the rank, but not on the damping, the
integer power of the signed coefficient or the probability used to
average along the segment. All norms are on the log line.
-/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert

namespace Branch

variable {Ω : Type} [MeasurableSpace Ω] (P : Branch Ω)

/-- Existence, uniqueness among all bounded C¹ solutions, and the
higher derivative estimate for every such solution. -/
def Higher (C : ℕ → ℝ) : Prop :=
  ∀ n j : ℕ, 1 ≤ j → ∀ γ ∈ Icc (0:ℝ) 1, ∀ (y : ℝ → ℝ) (M : ℝ),
    SmoothBound (n+1) y M →
    (∃! f : C1, P.Solves j γ f.val y) ∧
    ∀ f : C1, P.Solves j γ f.val y → SmoothBound (n+1) f.val (C n*M)

variable {P} {w : Test} {l δ B D E γ M : ℝ} {n j : ℕ}

theorem all_powers (m : P.Margin w l δ) (d : P.mass ≤ D) (c : P.Controlled E)
    (h : P.Powers 1 B) (p : 1 ≤ j) (g : γ ∈ Icc (0:ℝ) 1)
    {y : ℝ → ℝ} (a : SmoothBound (n+1) y M) :
    ∃! f : C1, P.Solves j γ f.val y := by
  rcases p.eq_or_lt with i|i
  · subst j
    obtain ⟨f,v⟩ := (c γ g).1.2 a.toC1
    have eq (k : C1) : P.Solves 1 γ k.val y ↔ P.system γ k = a.toC1 := by
      unfold Solves
      rw [T_one]
      exact ⟨fun z => C1.ext z,fun z u => by rw [← system_val,z]; rfl⟩
    exact ⟨f,(eq f).mpr v,fun k z => (c γ g).1.1 (((eq k).mp z).trans v.symm)⟩
  obtain ⟨f,v⟩ := h.solve m d i g a.toC1
  refine ⟨f,v,fun k t => ?_⟩
  have eq : k.val = f.val := m.unique i g _ _ fun u => (t u).trans (v u).symm
  exact C1.ext fun u => by rw [eq]

theorem hierarchy (m : P.Margin w l δ) (d : P.mass ≤ D) (e : 0 < E)
    (c : P.Controlled E) {B : ℕ → ℝ} (h : ∀ n : ℕ, P.Powers (n+1) (B n)) :
    P.Higher (fun n => cost w δ (B n) D E n) := by
  intro n j p γ g y M a
  exact ⟨all_powers m d c (h 0) p g a,fun f v => bootstrap m d e c (h n) p g a v⟩

end Branch

namespace Cubic
open Slightly
variable {a : ℝ} {ν : Measure ℝ≥0∞} [IsProbabilityMeasure ν]

theorem all_orders (F : Fixed a ν) :
    ∃ ε > (0:ℝ), ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧
      ∀ Q : Skipped, Q.Perturb (data a ν) ε → Q.branch.Higher C := by
  obtain ⟨ε,p,E,e,A,h⟩ := robust_bounds F
  choose B b s using fun n : ℕ => Skipped.powers (n+1)
  let C := fun n => Branch.cost A.w (A.δ/2) (B n) 5 E n
  refine ⟨ε,p,C,fun n => Branch.cost_pos e (b n) (by norm_num) n,fun Q j => ?_⟩
  obtain ⟨c,m,t⟩ := h Q j
  have g : Q.branch.Margin A.w A.l (A.δ/2) := ⟨A.lp,half_pos A.dp,A.lo,t⟩
  exact Branch.hierarchy g m e c (B := B) fun n => s n Q

theorem nearby_higher (F : Fixed a ν) :
    ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ ∀ᶠ z in 𝓝 (a,logLaw (mark ν)),
      ∀ (m : Measure ℝ≥0∞) [IsProbabilityMeasure m], (∀ᵐ x ∂(mark m).law, 0 < x) →
        logLaw (mark m) = z.2 → (data z.1 m).branch.Higher C := by
  obtain ⟨ε,p,C,j,h⟩ := all_orders F
  refine ⟨C,j,?_⟩
  filter_upwards [near_pairs F p] with z l m _ t e using h _ (l m t e)

end Cubic
end SparseLaw.Slope.LogInsert

namespace SparseLaw.Slope.Survival.SegmentInput
open LogInsert Slightly

theorem higher {x : ℝ} (p : 0 < x) :
    ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ ∀ᶠ z in 𝓝 (centre p), ∀ S : SegmentInput,
      S.point = z → S.operator.Higher C := by
  let _ := (fix_fixed p).prob
  obtain ⟨ε,t,C,j,h⟩ := Cubic.all_orders (fix_fixed p)
  refine ⟨C,j,?_⟩
  filter_upwards [near_segments p t] with z l S e using h _ (l S e)

end SparseLaw.Slope.Survival.SegmentInput
