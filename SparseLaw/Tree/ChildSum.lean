module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

@[expose] public section


/-! Branching structures with two kinds of children, and their normalized child sums.

A `Tree α` gives every vertex v : α a finite list of V-children (`true`) and of U-children (`false`).
It need not be random or acyclic. `avg d v b f` is d⁻¹ Σ f over the b-children of v. Along the
V-children alone, `gen d n v` is the size of generation n below v divided by dⁿ. The random tree of
`Tree/TwoType` is an instance, and all messages on it are functions of the vertex. -/
noncomputable section
namespace SparseLaw.LogRatio

/-- The children of every vertex: V-children for `true`, U-children for `false`. -/
structure Tree (α : Type*) where
  size : α → Bool → ℕ
  child : (v : α) → (b : Bool) → Fin (size v b) → α

namespace Tree
variable {α : Type*} (T : Tree α) {d : ℝ}

/-- The normalized child sum d⁻¹ Σ f(child) on one side. -/
def avg (d : ℝ) (v : α) (b : Bool) (f : α → ℝ) : ℝ :=
  (∑ i, f (T.child v b i)) / d

/-- The normalized size of generation n, counted along V-children. -/
def gen (d : ℝ) : ℕ → α → ℝ
  | 0, _ => 1
  | k+1, v => T.avg d v true (gen d k)

/-- The child sum of a nonnegative function is nonnegative. -/
lemma nonneg (hd : 0 < d) (v : α) (b : Bool) {f : α → ℝ} (hf : ∀ w, 0 ≤ f w) :
    0 ≤ T.avg d v b f := div_nonneg (Finset.sum_nonneg fun _ _ => hf _) hd.le

/-- The normalized generation sizes are nonnegative. -/
lemma gen_nonneg (hd : 0 < d) (k : ℕ) (v : α) : 0 ≤ T.gen d k v := by
  induction k generalizing v with
  | zero => exact zero_le_one
  | succ k ih => exact T.nonneg hd v true ih

end Tree
end SparseLaw.LogRatio
