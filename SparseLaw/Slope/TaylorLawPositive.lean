module

public import SparseLaw.Slope.TaylorLawContinuous
public import SparseLaw.Slope.PoissonRadialInsertion

@[expose] public section


/-! # Joint interior regularity of the spectral observable -/
open MeasureTheory Set Real Filter Topology Metric
open scoped NNReal ContDiff
noncomputable section
namespace SparseLaw.Slope.LogInsert.Nodes
open Weak Survival Slightly SpectralEdge

theorem all_changes : AllChanges := by
  intro L I B q b p j
  exact ⟨fun n f k x a U V ps l t h => L.J_insert f b p (j x a) U V h ps l,
    fun n k x a U V ps _ t h => L.radialJ_insert b (j x a) U V h ps k⟩

variable {μ : ℝ≥0 → Measure ℂ} [∀ d, IsProbabilityMeasure (μ d)]
  (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d))
include hμ

theorem positive_nodes : UniformNodes (radialWindow μ) := joint_nodes hμ all_changes

theorem positive_smooth (d : ℝ) (p : 1 ≤ d) :
    ContDiffOn ℝ ∞ (fun x => radialWindow μ (d,x)) {x | 0 < x ∧ (d-1)*x < 1} := by
  rw [contDiffOn_infty]
  intro n x v
  obtain ⟨δ,C,t,b,h⟩ := positive_nodes hμ ⟨(d,x),p,v⟩ (n+1)
  have e := h d p (by simpa using t)
  exact ((e.smooth b isOpen_ball).1.contDiffAt (ball_mem_nhds x t)).contDiffWithinAt

theorem positive_joint (i : ℕ) :
    ContinuousOn (fun z => iteratedDeriv i (fun x => radialWindow μ (z.1,x)) z.2) interiorWindow := by
  have h (k : ℕ) : UniformNodes (fun z => iteratedDeriv k (fun x => radialWindow μ (z.1,x)) z.2) := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using positive_nodes hμ
    | succ k ih => simp only [iteratedDeriv_succ]; exact ih.prime
  induction i with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact (window_value hμ).mono fun _ v => ⟨v.1,v.2.1.le,v.2.2⟩
  | succ i ih =>
    simp only [iteratedDeriv_succ]
    exact (h i).cont_prime ih

end SparseLaw.Slope.LogInsert.Nodes
