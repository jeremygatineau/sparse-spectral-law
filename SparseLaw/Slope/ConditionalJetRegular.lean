module

public import SparseLaw.Slope.ConditionalJetTame

@[expose] public section


/-! # Uniform divided differences on the surviving labels

Adjoin the new anchor to the auxiliary parameters. The active point
remains the right endpoint at every depth.
-/
open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet
open Stationary.Tree Parameters

abbrev Node (I : Type) := I × ℝ
def base {I : Type} (P : I → Parameters) (z : Node I) := P z.1
def anchor {I : Type} (z : Node (Node I)) := z.1
def active {I : Type} (z : Node (Node I)) : Node I := (z.1.1,z.2)
def pairs {I : Type} (l : Filter (Node I)) :=
  comap anchor l ⊓ comap active l ⊓ 𝓟 {z : Node (Node I) | z.2 ≠ z.1.2}
def diff {I : Type} (f : Node I → Ω → ℝ) (z : Node (Node I)) (y : Ω) :=
  (z.2-z.1.2)⁻¹ * (f (active z) y - f (anchor z) y)

variable {I : Type} {P : I → Parameters} {l : Filter (Node I)}
  {k : ℕ} {f g : Node I → Ω → ℝ}

lemma left : Tendsto anchor (pairs l) l := tendsto_comap.mono_left (inf_le_left.trans inf_le_left)
lemma right : Tendsto active (pairs l) l := tendsto_comap.mono_left (inf_le_left.trans inf_le_right)
lemma distinct : ∀ᶠ z in pairs l, z.2 ≠ z.1.2 := mem_inf_of_right (mem_principal.mpr fun _ h => h)

def Regular : ℕ → ∀ {I : Type}, (I → Parameters) → Filter (Node I) → (Node I → Ω → ℝ) → Prop
  | 0, _, P,l,f => Tame (base P) l f
  | k+1, _, P,l,f => Tame (base P) l f ∧
      Regular k (base P) (pairs l) (f ∘ anchor) ∧
      Regular k (base P) (pairs l) (f ∘ active) ∧ Regular k (base P) (pairs l) (diff f)

namespace Regular

lemma tame (h : Regular k P l f) : Tame (base P) l f := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

lemma fixed {a : I → Ω → ℝ} (h : Tame (base P) l (fun z => a z.1)) :
    Regular k P l (fun z => a z.1) := by
  induction k generalizing I with
  | zero => exact h
  | succ k ih =>
    refine ⟨h,ih (a := fun z : Node I => a z.1) (h.comp left),
      ih (a := fun z : Node I => a z.1) (h.comp (φ := active) right),?_⟩
    rw [show diff (fun z : Node I => a z.1) = fun _ _ => 0 by
      funext z w; simp [diff,active,anchor]]
    exact ih (a := fun _ _ => 0) (Tame.of_bound le_rfl (fun _ => measurable_const)
      (.of_forall fun _ _ => by simp))

lemma const (c : ℝ) : Regular k P l (fun _ _ => c) :=
  fixed (a := fun _ _ => c) (Tame.of_bound (abs_nonneg c) (fun _ => measurable_const)
    (.of_forall fun _ _ => le_rfl))

lemma add (h : Regular k P l f) (i : Regular k P l g) :
    Regular k P l (fun z w => f z w + g z w) := by
  induction k generalizing I with
  | zero => exact h.tame.add i.tame
  | succ k ih =>
    refine ⟨h.1.add i.1,ih h.2.1 i.2.1,ih h.2.2.1 i.2.2.1,?_⟩
    convert ih h.2.2.2 i.2.2.2 using 3
    simp only [diff]
    ring

lemma mul (h : Regular k P l f) (i : Regular k P l g) :
    Regular k P l (fun z w => f z w * g z w) := by
  induction k generalizing I with
  | zero => exact h.tame.mul i.tame
  | succ k ih =>
    refine ⟨h.1.mul i.1,ih h.2.1 i.2.1,ih h.2.2.1 i.2.2.1,?_⟩
    convert (ih h.2.2.2 i.2.2.1).add (ih h.2.1 i.2.2.2) using 3
    simp only [diff,Function.comp_apply]
    ring

lemma sub (h : Regular k P l f) (i : Regular k P l g) :
    Regular k P l (fun z w => f z w - g z w) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add ((const (-1)).mul i)

lemma side_diff (b : Bool) (f : Node I → Ω → ℝ) (z : Node (Node I)) :
    sumAt b (diff f z) = diff (fun i => sumAt b (f i)) z := by
  change sumAt b ((z.2-z.1.2)⁻¹ • (f (active z)-f (anchor z))) = _
  rw [sum_smul,sum_sub]
  rfl

lemma side {D : ℝ≥0} (h : Regular k P l f) (cap : ∀ᶠ i in l, (base P i).d ≤ D)
    (b : Bool) : Regular k P l (fun z => sumAt b (f z)) := by
  induction k generalizing I with
  | zero => exact h.tame.side cap b
  | succ k ih =>
    refine ⟨h.1.side cap b,ih h.2.1 (left.eventually cap),ih h.2.2.1 (right.eventually cap),?_⟩
    exact (funext (side_diff b f)) ▸ ih h.2.2.2 (right.eventually cap)

end Regular
end SparseLaw.Slightly.ConditionalJet
