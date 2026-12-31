module

public import SparseLaw.Flow.FieldBudget

@[expose] public section


/-! Root tests in Poisson insertion. The position of the distinguished
edge is needed if the test also reads the original order at the root. -/
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Flow
open Stationary.Tree

/-- Restore the outgoing list, inserting the second environment into slot i. -/
def restore (i : ℕ) (e : Edge) : Star :=
  let w := unpack e.1
  ((w.1.1 + 1, fun j => if j < i then w.1.2 j else
    if j = i then e.2 else w.1.2 (j-1)), w.2)

@[fun_prop] lemma measurable_restore (i : ℕ) : Measurable (restore i) := by
  unfold restore
  refine (Measurable.prodMk (Measurable.prodMk (by fun_prop) ?_) (by fun_prop))
  apply measurable_pi_iff.mpr
  intro j
  split_ifs <;> fun_prop

lemma restore_cut (w : Star) (i : ℕ) (hi : i ∈ Finset.range w.1.1) :
    restore i (cut w i) = w := by
  have h := Finset.mem_range.mp hi
  simp only [restore, cut, unpack_pack, Function.comp_apply, Nat.sub_add_cancel (by omega : 1 ≤ w.1.1)]
  congr 2
  funext j
  unfold skip
  split_ifs <;> try rfl
  all_goals try omega
  all_goals exact congrArg w.1.2 (by omega)

end SparseLaw.Flow
