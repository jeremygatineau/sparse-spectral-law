module

public import SparseLaw.Slope.TaylorLawSelected
public import SparseLaw.Slope.TaylorLawTests
public import SparseLaw.Slope.TaylorLawUniform

@[expose] public section


/-! # A degree fibre of the actual positive window -/
open MeasureTheory Set Real Filter Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Nodes
open Weak Survival Slightly SpectralEdge

structure Fibre (I : Set ℝ) (D B q : ℝ) (K : ℕ → ℝ) where
  d : ℝ≥0
  hd : 1 < (d:ℝ)
  cap : (d:ℝ) ≤ D
  b : 0 < B
  p : 0 < q
  price : ℝ → Price
  at_price : ∀ x ∈ I, Inward.price (d-1) x = price x
  interior : ∀ x ∈ I, Inward.interior d B q x
  dual : ∀ z ∈ I, ∀ y ∈ I,
    let S := segmentAt hd (price z) (selected hd (price z)) (selected hd (price y))
    (S.lists.average S.hb (volume : Measure UnitSeg)).Dual K

namespace Fibre
variable {I : Set ℝ} {D B q : ℝ} {K : ℕ → ℝ} (W : Fibre I D B q K)

def input (x : ℝ) := selected W.hd (W.price x)
def L := (path W.hd (W.price 0) (W.price 0)).lists
def seg (z y : ℝ) := segmentAt W.hd (W.price z) (W.input z) (W.input y)

lemma same_J (x : ℝ) (f : Test) :
    W.L.J f = (path W.hd (W.price x) (W.price x)).lists.J f := by
  rfl

lemma same_R (x : ℝ) : W.L.radialJ = (path W.hd (W.price x) (W.price x)).lists.radialJ := by
  rfl

lemma segment_J (z y : ℝ) (f : Test) : W.L.J f = (W.seg z y).lists.J f := by
  rfl

def equation (n : ℕ) (h : ∀ f : UnitTest n, Changes (W.L.J f.k.val) (n+2) I) :
    Equation I W.input n (Lists.lawCap n D B q) (K n) where
  J f := W.L.J f.k.val
  mixed f := log_mixed W.L f W.cap W.b W.p W.interior (h f)
  fixed f x p := by
    rw [W.same_J x]
    exact selected_fixed_read W.hd (W.price x) (W.at_price x p) f
  A z y := ((W.seg z y).action n).adjoint
  average z a y _ f := by
    rw [W.segment_J z y]
    apply poisson_average (W.input z) (W.input y) a (W.at_price z a)
    rw [show (segmentAt W.hd (W.price z) (W.input z) (W.input y)).lists.J f.k.val =
      W.L.J f.k.val from (W.segment_J _ _ _).symm]
    exact log_mixed W.L f W.cap W.b W.p W.interior (h f)
  inverse z a y b σ := by
    have t := (W.dual z a y b n 1 ⟨zero_le_one,le_rfl⟩).2 σ
    change ‖σ‖ ≤ K n * ‖σ - (1:ℝ) • ((W.seg z y).action n).adjoint σ‖ at t
    rwa [one_smul] at t

def data {μ : ℝ≥0 → Measure ℂ} [∀ a, IsProbabilityMeasure (μ a)]
    (hμ : ModelEdge.Weak W.d (μ W.d)) (r : ℕ)
    (h : ∀ i < r+1, ∀ f : UnitTest (2*i), Changes (W.L.J f.k.val) (2*i+2) I)
    (g : Changes W.L.radialJ (2*(r+1)) I) :
    Data I r (fun i => Lists.lawCap (2*i) D B q) (fun i => K (2*i))
      (Lists.radialCap (2*(r+1)) D B) (fun x => radialWindow μ (W.d,x)) where
  law := W.input
  reads := W.L.radialJ
  equation i p := ⟨W.equation _ (h i p)⟩
  mixed := radial_mixed W.L W.cap W.b W.interior g
  size x u := by
    have b := W.L.radial_budget W.cap W.b (W.interior x u) (W.input x) []
      (k := 0) (n := 2*(r+1)) (by simp [used])
    simpa only [List.map_nil,size,List.prod_nil,mul_one] using b
  value x u := by
    rw [W.same_R x]
    exact (selected_radial_read W.hd (W.price x) (W.at_price x u) hμ).symm

end Fibre
end SparseLaw.Slope.LogInsert.Nodes
