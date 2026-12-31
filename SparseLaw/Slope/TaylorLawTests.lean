module

public import SparseLaw.Slope.TaylorLawBudget
public import SparseLaw.Slope.PoissonReadAffine

@[expose] public section


/-! # From marked Poisson estimates to the divided difference interface -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Nodes
open Weak Inward
variable {I : Set ℝ} {D B q : ℝ} {n : ℕ}

def Changes (J : Read) (N : ℕ) (I : Set ℝ) := ∀ (a : ℕ) x, x ∈ I →
  ∀ (U V : LogProb) (ps : List LogPair), a+2*ps.length+2 ≤ N →
    ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun u => J a x (U.blend V u) ps)
      (J a x (U.blend V t) (U.pair V::ps)) (Icc 0 1) t

lemma affine_of_contrast {F : LogPair → ℝ} (P : LogProb) (h : Contrast F) :
    ∃ g : LogProb → ℝ, AffineRead g ∧ ∀ U V, F (U.pair V) = g V-g U :=
  ⟨fun U => F (P.pair U),fun U V => h.blend U V P,fun U V => h.sub U V P⟩

lemma log_mixed (L : Lists) (f : UnitTest n) (hd : (L.d:ℝ) ≤ D) (b : 0 < B) (p : 0 < q)
    (j : ∀ x ∈ I, Inward.interior L.d B q x) (a : Changes (L.J f.k.val) (n+2) I) :
    Mixed (L.J f.k.val) (n+2) I (Lists.lawCap n D B q) where
  bound _ x u P s l t := L.J_budget hd b p (j x u) P s l t f
  price _ x u P ps t := L.J_price f b p (j x u) P ps t
  insert := a
  affine _ x u P ps t := affine_of_contrast P (L.J_contrast f b p (j x u) P ps t)

lemma radial_mixed (L : Lists) (hd : (L.d:ℝ) ≤ D) (b : 0 < B)
    (j : ∀ x ∈ I, Inward.interior L.d B q x) (a : Changes L.radialJ n I) :
    Mixed L.radialJ n I (Lists.radialCap n D B) where
  bound _ x u P s _ t := L.radial_budget hd b (j x u) P s t
  price k x u P ps _ := L.radialJ_price b (j x u) P ps k
  insert := a
  affine k x u P ps _ := affine_of_contrast P (L.radialJ_contrast b (j x u) P ps k)

end SparseLaw.Slope.LogInsert.Nodes
