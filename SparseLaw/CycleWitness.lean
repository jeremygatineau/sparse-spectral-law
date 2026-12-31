module



@[expose] public section
/-! Deterministic ingredient of the cycle bound.
A directed closed walk through v supplies a forward and a backward
walk of every fixed length, allowing repetition. No probability assumptions. -/
namespace SparseLaw

variable {V : Type} {E : V → V → Prop}

/-- A walk from v of exactly k edges, with unrestricted endpoint. -/
def WalkAt (E : V → V → Prop) (v : V) : Nat → Prop
  | 0 => True
  | k + 1 => ∃ w, E v w ∧ WalkAt E w k

/-- A periodic orbit, with its successor and predecessor read cyclically. -/
structure Orbit (E : V → V → Prop) where
  vertex : Int → V
  period : Nat
  positive : 0 < period
  repeats : ∀ i, vertex (i + period) = vertex i
  edge : ∀ i, E (vertex i) (vertex (i + 1))

theorem walks_both_ways (o : Orbit E) (k : Nat) (i : Int) :
    WalkAt E (o.vertex i) k ∧ WalkAt (fun v w => E w v) (o.vertex i) k := by
  induction k generalizing i with
  | zero => exact ⟨True.intro, True.intro⟩
  | succ k ih =>
    constructor
    · exact ⟨o.vertex (i + 1), o.edge i, (ih (i + 1)).1⟩
    · refine ⟨o.vertex (i - 1), ?_, (ih (i - 1)).2⟩
      simpa using o.edge (i - 1)

end SparseLaw
