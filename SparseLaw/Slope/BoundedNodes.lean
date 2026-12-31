module

public import SparseLaw.Slope.TaylorLawRegular
public import SparseLaw.Tools.BoundedSlopes

@[expose] public section


/-! # Bounded iterated slopes are bounded divided differences at ordered nodes -/
namespace SparseLaw.Slope.LogInsert.Nodes
variable {I S : Set ℝ} {f : ℝ → ℝ} {C : ℝ} {r : ℕ}

lemma of_bddSlopes (h : BddSlopes C r S f) (l : I ⊆ S) : Bounded C r I f := by
  intro xs x a p
  have v := p.mono l
  clear l p
  induction xs generalizing r S f with
  | nil => exact h.bound x v
  | cons z xs ih =>
    cases r with
    | zero => simp at a
    | succ r => exact ih (h.2 z v.1) (by simpa using a) v.2

end SparseLaw.Slope.LogInsert.Nodes
