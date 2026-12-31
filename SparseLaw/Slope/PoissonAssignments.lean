module

public import SparseLaw.Slope.PoissonMixedLists
public import SparseLaw.Slope.PoissonLogProb

@[expose] public section


/-! # Label distinct Poisson positions by the order of deletion

The head of the assignment is integrated last. All earlier labels are
strictly below its index, so their translations keep this mark fixed. -/
open MeasureTheory Real
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Weak

abbrev Slot := Bool × LogPair × ℕ
abbrev Sums := ℝ × ℝ
def addMark (d : ℝ) (b : Bool) (z : Sums) (t : ℝ) : Sums :=
  if b then (z.1+exp t/d,z.2) else (z.1,z.2+exp t/d)

def side (b : Bool) : List Slot → Finset ℕ
  | [] => ∅
  | p::ps => if p.1 = b then insert ps.length (side b ps) else side b ps

def positions : List Slot → List (Position ℕ)
  | [] => []
  | p::ps => positions ps ++ [⟨ps.length,p.2.1,p.2.2⟩]

def applySlots (d : ℝ) (F : Sums → ℝ) : List Slot → Sums → ℝ
  | [], z => F z
  | p::ps, z => p.2.1.applyDiff (fun t => applySlots d F ps (addMark d p.1 z t))

lemma below (b : Bool) (ps : List Slot) {j : ℕ} (h : j ∈ side b ps) : j < ps.length := by
  induction ps with
  | nil => simp [side] at h
  | cons p ps ih =>
    rw [side] at h
    split at h
    · rcases Finset.mem_insert.mp h with rfl|a
      · simp
      exact Nat.lt_succ_of_lt (ih a)
    exact Nat.lt_succ_of_lt (ih h)

lemma position_lt (ps : List Slot) (p : Position ℕ) (h : p ∈ positions ps) :
    p.index < ps.length := by
  induction ps with
  | nil => simp [positions] at h
  | cons z ps ih =>
    simp only [positions,List.mem_append,List.mem_singleton] at h
    rcases h with a|rfl
    · exact Nat.lt_succ_of_lt (ih a)
    simp

lemma insert_append (ps qs : List (Position ℕ)) (f : (ℕ → ℝ) → ℝ) :
    insertAll (ps++qs) f = insertAll qs (insertAll ps f) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih => exact ih _

lemma insert_congr (ps : List (Position ℕ)) (n : ℕ) (b : ∀ p ∈ ps, p.index < n)
    (f g : (ℕ → ℝ) → ℝ) (x y : ℕ → ℝ)
    (h : ∀ u v : ℕ → ℝ, (∀ j < n, u j = v j) → (∀ j ≥ n, u j = x j) →
      (∀ j ≥ n, v j = y j) → f u = g v) (a : ∀ j < n, x j = y j) :
    insertAll ps f x = insertAll ps g y := by
  induction ps generalizing f g with
  | nil => exact h x y a (fun _ _ => rfl) (fun _ _ => rfl)
  | cons p ps ih =>
    refine ih (fun q t => b q (by simp [t])) _ _ ?_
    intro u v l m r
    apply congrArg p.pair.applyDiff
    funext t
    have i := b p (by simp)
    apply h
    · intro j s; simp [marks,l j s]
    · intro j s; simp [marks,m j s,show j ≠ p.index by omega]
    intro j s; simp [marks,r j s,show j ≠ p.index by omega]

def filled (d : ℝ) (ps : List Slot) (z : Sums) (w : ℕ → ℝ) : Sums :=
  (pile d z.1 (side true ps) (0,w),pile d z.2 (side false ps) (0,w))

lemma side_sum (d : ℝ) (b : Bool) (p : Slot) (ps : List Slot) (u v : ℕ → ℝ)
    (l : ∀ j < ps.length, u j = v j) (t : ℝ) (m : u ps.length = t) :
    (∑ i ∈ side b (p::ps), exp (u i)/d) =
      (if p.1 = b then exp t/d else 0) + ∑ i ∈ side b ps, exp (v i)/d := by
  have e : (∑ i ∈ side b ps, exp (u i)/d) = ∑ i ∈ side b ps, exp (v i)/d :=
    Finset.sum_congr rfl fun j h => by rw [l j (below _ _ h)]
  rw [side]
  split
  · rw [Finset.sum_insert (fun h => (lt_irrefl _ (below _ _ h))),m,e]
  rw [zero_add,e]

theorem slots_eq (d : ℝ) (F : Sums → ℝ) (ps : List Slot) (z : Sums) :
    applySlots d F ps z = insertAll (positions ps) (fun w => F (filled d ps z w)) 0 := by
  induction ps generalizing z with
  | nil => simp [applySlots,positions,insertAll,filled,pile,side]
  | cons p ps ih =>
    rw [applySlots,positions,insert_append,insertAll,insertAll,put]
    apply congrArg p.2.1.applyDiff
    funext t
    rw [ih]
    symm
    apply insert_congr _ ps.length (position_lt ps)
    · intro u v l m _
      have a : u ps.length = t := (m _ le_rfl).trans (by simp [marks])
      apply congrArg F
      unfold filled pile
      dsimp only
      rw [side_sum d true p ps u v l t a,side_sum d false p ps u v l t a]
      cases h : p.1 <;> simp [addMark,add_assoc]
    intro j h
    simp [marks,ne_of_lt h]

end SparseLaw.Slope.LogInsert.Inward
