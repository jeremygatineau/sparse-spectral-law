module

public import SparseLaw.Slope.TaylorLawRegion

@[expose] public section


/-! # Uniform differences through degree one

First restrict the supercritical estimates to a common interval.
Pass every finite set of nodes to the critical face by continuity
of the value. No continuity of coefficients is needed here. -/
open MeasureTheory Set Real Filter Topology Metric
open scoped NNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Nodes
open Weak Survival Slightly SpectralEdge

def LawChanges (L : Lists) (I : Set ℝ) :=
  (∀ n, ∀ f : UnitTest n, Changes (L.J f.k.val) (n+2) I) ∧
  (∀ n, Changes L.radialJ n I)

def AllChanges := ∀ (L : Lists) (I : Set ℝ) (B q : ℝ), 0 < B → 0 < q →
  (∀ x ∈ I, Inward.interior L.d B q x) → LawChanges L I

def UniformNodes (F : ℝ × ℝ → ℝ) := ∀ (w : PositiveWindow) (k : ℕ),
  ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ d : ℝ, 1 ≤ d → |d-w.val.1| < δ →
    Bounded C k (ball w.val.2 δ) (fun x => F (d,x))

lemma dd_tendsto {I : Set ℝ} {x : ℝ} {xs : List ℝ} {F : ℝ × ℝ → ℝ}
    (p : Valid I xs x) {d : ℝ} {l : Filter ℝ}
    (h : ∀ y ∈ I, Tendsto (fun u => F (u,y)) l (𝓝 (F (d,y)))) :
    Tendsto (fun u => dd xs (fun y => F (u,y)) x) l (𝓝 (dd xs (fun y => F (d,y)) x)) := by
  induction xs generalizing I F with
  | nil => exact h x p
  | cons z xs ih =>
    refine ih p.2 (F := fun w => slope (fun y => F (w.1,y)) z w.2) ?_
    intro y q
    simp only [slope_def_module]
    exact ((h y q.1).sub (h z p.1)).const_smul (y-z)⁻¹

variable {μ : ℝ≥0 → Measure ℂ} [∀ d, IsProbabilityMeasure (μ d)]
  (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d))
include hμ

lemma critical_pass (y : ℝ) (p : 0 < y) :
    Tendsto (fun d => radialWindow μ (d,y)) (𝓝[>] (1:ℝ)) (𝓝 (radialWindow μ (1,y))) := by
  apply (window_at_one hμ p.le).tendsto.comp
    (show Tendsto (fun d => (d,y)) (𝓝[>] (1:ℝ)) (𝓝[RadialTaylor.window] (1,y)) from ?_)
  have l : Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1) := nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨l.prodMk_nhds tendsto_const_nhds,?_⟩
  have t := (l.sub_const 1).mul_const y
  rw [sub_self,zero_mul] at t
  filter_upwards [self_mem_nhdsWithin,t.eventually (gt_mem_nhds zero_lt_one)] with d hd a
  exact ⟨(show 1 < d from hd).le,p.le,a⟩

theorem joint_nodes (a : AllChanges) : UniformNodes (radialWindow μ) := by
  intro w k
  obtain ⟨δ,D,B,q,K,p,b,g⟩ := region w
  let C := fun i => Lists.lawCap (2*i) D B q
  let H := fun i => K (2*i)
  let M := Lists.radialCap (2*(k+1)) D B
  let V := scalarCost C H k M
  let ε := min δ w.val.2
  have e : (0:ℝ) < ε := lt_min p w.property.2.1
  have m : 0 ≤ M := Lists.radialCap_nn _ _ _
  have E (d : ℝ) (h : 1 < d) (j : |d-w.val.1| < ε) :
      Bounded V (k+1) (ball w.val.2 δ) (fun x => radialWindow μ (d,x)) := by
    obtain ⟨W,r⟩ := g d h (j.trans_le (min_le_left _ _))
    obtain ⟨u,v⟩ := a W.L _ B q W.b W.p W.interior
    subst d
    exact (W.data (hμ W.d W.hd) k (fun i _ => u (2*i)) (v _)).scalar_bound
      (fun i => Lists.lawCap_nn _ _ _ _) (fun i => (b _).le) m (convex_ball _ _)
  refine ⟨ε,V,e,scalarCost_nn _ _ _ m,fun d hd j xs x l z => ?_⟩
  have f (d : ℝ) (h : 1 < d) (r : |d-w.val.1| < ε) :=
    E d h r xs x (l.trans (Nat.le_succ _)) (z.mono (ball_subset_ball (min_le_left _ _)))
  rcases hd.eq_or_lt with rfl|h
  · have h (y : ℝ) (o : y ∈ ball w.val.2 ε) : 0 < y := by
      rw [mem_ball,Real.dist_eq] at o
      have t := (abs_lt.mp o).1
      have u : ε ≤ w.val.2 := min_le_right _ _
      linarith
    apply le_of_tendsto (dd_tendsto z (fun y o => critical_pass hμ y (h y o))).norm
    have t : Tendsto (fun d => |d-w.val.1|) (𝓝[>] (1:ℝ)) (𝓝 |1-w.val.1|) :=
      ((show Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1) from nhdsWithin_le_nhds).sub_const _).abs
    filter_upwards [self_mem_nhdsWithin,t.eventually (gt_mem_nhds j)] with d a r using f d a r
  exact f d h j

end SparseLaw.Slope.LogInsert.Nodes
