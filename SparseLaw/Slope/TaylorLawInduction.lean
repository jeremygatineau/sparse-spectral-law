module

public import SparseLaw.Slope.TaylorLawTop

@[expose] public section


/-! # The divided difference induction for a stationary law

At order k+1 the input difference is estimated at rank 2k. The only
inverse used is the one for the ordinary segment at the anchor speed. -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Nodes
open Weak
variable {I : Set ℝ} {P : ℝ → LogProb} {C D M : ℝ} {k n : ℕ}

structure Equation (I : Set ℝ) (P : ℝ → LogProb) (n : ℕ) (C D : ℝ) where
  J : UnitTest n → Read
  mixed : ∀ f, Mixed (J f) (n+2) I C
  fixed : ∀ f y, y ∈ I → J f 0 y (P y) [] = eval f (markLaw n (P y))
  A : ℝ → ℝ → Law n →L[ℝ] Law n
  average : ∀ z ∈ I, ∀ y ∈ I, ∀ f, Average (J f) f (A z y) z (P z) (P y)
  inverse : ∀ z ∈ I, ∀ y ∈ I, ∀ σ, ‖σ‖ ≤ D * ‖σ - A z y σ‖

def next (k : ℕ) (C D M : ℝ) :=
  D * (cost C M k + k * (cost C M k*M))

lemma Equation.step (E : Equation I P (2*k) C D) (c : Convex ℝ I)
    (b : 0 ≤ C) (d : 0 ≤ D) (m : 0 ≤ M) (p : Good M k I P)
    {xs : List ℝ} {z x : ℝ} (v : Valid I (z::xs) x) (r : xs.length = k) :
    ‖dd (z::xs) (fun y => markLaw (2*k) (P y)) x‖ ≤ next k C D M := by
  refine (E.inverse z v.1 x v.last _).trans (mul_le_mul_of_nonneg_left ?_ d)
  have g := cost_nn b m k
  apply Weak.norm_le (by positivity)
  intro f
  have a : Controls (E.J f) (2*k+2) I k M (cost C M k) := controls (E.mixed f) c b m k
  have l : 0+used []+2*(xs.length+1) ≤ 2*k+2 := by simp [used]; omega
  have u := price_bound (E.mixed f) a c (direct I) p l v r.le
  have t := top_bound (E.mixed f) a g p r le_rfl v
    (fun y h => (E.average z v.1 y h f).int) (E.average z v.1 x v.last f)
  have e := dd_congr v (E.fixed f)
  simp only [dd_map] at e
  rw [map_sub,← e,show dd (z::xs) (fun y => E.J f 0 y (P y) []) x = _ from
    split (E.J f) 0 id P [] z x xs,add_sub_assoc,Real.norm_eq_abs]
  exact (abs_add_le _ _).trans (add_le_add (by simpa [size,direct] using u) t)

def lawCost (C D : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => max (lawCost C D k) (next k (C k) (D k) (lawCost C D k))

lemma lawCost_nn (C D : ℕ → ℝ) (k : ℕ) : 0 ≤ lawCost C D k := by
  induction k with
  | zero => exact le_rfl
  | succ k h => exact h.trans (le_max_left _ _)

theorem stationary {C D : ℕ → ℝ} (b : ∀ i, 0 ≤ C i) (d : ∀ i, 0 ≤ D i)
    (c : Convex ℝ I) (E : ∀ i < k, Nonempty (Equation I P (2*i) (C i) (D i))) :
    Good (lawCost C D k) k I P := by
  induction k with
  | zero => exact fun _ _ _ l => False.elim (Nat.not_lt_zero _ l)
  | succ k ih =>
    have p := ih (fun i h => E i (by omega))
    intro z xs x l v
    rw [lawCost]
    rcases (Nat.le_of_lt_succ l).eq_or_lt with r|r
    · obtain ⟨e⟩ := E k (by omega)
      rw [r]
      exact (e.step c (b k) (d k) (lawCost_nn C D k) p v r).trans (le_max_right _ _)
    exact (p _ _ _ r v).trans (le_max_left _ _)

theorem observable {J : Read} (h : Mixed J n I C) (c : Convex ℝ I) (b : 0 ≤ C)
    (m : 0 ≤ M) (p : Good M k I P) (r : 2*k ≤ n)
    (xs : List ℝ) (x : ℝ) (l : xs.length ≤ k) (v : Valid I xs x) (z : xs ≠ []) :
    |dd xs (fun y => J 0 y (P y) []) x| ≤ cost C M k := by
  have q := List.length_pos_iff.mpr z
  simpa only [size,List.map_nil,List.prod_nil,mul_one,direct,id_eq] using
    controls h c b m k (direct I) P xs x l v (p.lower l le_rfl) 0 []
      (by simp [used]; omega) (by simp [used]; omega)

end SparseLaw.Slope.LogInsert.Nodes
