module

public import SparseLaw.Slope.PoissonAssignments

@[expose] public section


/-! # The two fixed-list estimates for any assignment of signed positions -/
open MeasureTheory Real
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Weak Slightly Chart

def logRead (f : Test) (k : ℕ) (d r s y : ℝ) (z : Sums) :=
  if z.1 = 0 then 0 else
    iteratedDeriv k (fun x => anti f (output d r s z.1 z.2 x)) y

def radialRead (k : ℕ) (d y : ℝ) (z : Sums) :=
  iteratedDeriv k (fun x => z.1*z.2/(price (d-1) x + z.1*z.2)) y

variable {d r B q y D : ℝ} {n k : ℕ} (ps : List Slot) {z : Sums}
  (h : 1 < d) (u : 0 ≤ z.1) (v : 0 ≤ z.2) (b : 0 < B) (a : interior d B q y)

lemma insert_zero (qs : List (Position ℕ)) :
    insertAll qs (fun _ => 0) = fun _ => 0 := by
  induction qs with
  | nil => rfl
  | cons p qs ih =>
    rw [insertAll,show put p.pair p.index (fun _ => 0) = fun _ => 0 by
      funext x; simp [put,LogPair.applyDiff]]
    exact ih

include h u v b a in
theorem assigned_log (p : 0 < q) (i : 0 < r) (j : r < 1)
    (g : (d-1)/(1-r)/B/q ≤ D) (l : 1 ≤ k+ranks (positions ps))
    (t : k+ranks (positions ps) ≤ n+2) (f : UnitTest n) :
    ∀ᵐ s ∂expo, |applySlots d (logRead f.k.val k d r s y) ps z| ≤
        B^k*major (n+1) (budget (n+1) D) s*norms (positions ps) := by
  have dp := zero_lt_one.trans h
  have w : (∀ x, 0 < pile d z.1 (side true ps) x) ∨ (∀ x, pile d z.1 (side true ps) x = 0) := by
    rcases (side true ps).eq_empty_or_nonempty with e|e
    · rcases u.eq_or_lt with t|t
      · right; simp [pile,e,← t]
      left; simpa [pile,e]
    left
    intro x
    exact add_pos_of_nonneg_of_pos u (Finset.sum_pos (fun i _ => div_pos (exp_pos _) dp) e)
  rcases w with w|w
  · filter_upwards [mixed_lists h u v (side true ps) (side false ps) b a (positions ps)
      p i j g w l t f 0] with s m
    rw [slots_eq]
    simp only [logRead,filled,(w _).ne',↓reduceIte]
    exact m
  filter_upwards [expo_pos] with s m
  rw [slots_eq]
  simp only [logRead,filled,w,↓reduceIte,insert_zero,abs_zero]
  have dp' : 0 ≤ D := (by have := sub_pos.mpr h; have := sub_pos.mpr j; positivity :
    0 ≤ (d-1)/(1-r)/B/q).trans g
  have y' := norms_nn (positions ps)
  have c : 0 ≤ budget (n+1) D := by
    unfold budget
    have := ratio_nn zero_le_one (n+1)
    have := ratio_nn (by positivity : 0 ≤ (2:ℝ)^(n+1+1)) (n+1)
    positivity
  have := chain_nn (M := budget (n+1) D) (n+1)
  unfold major
  positivity

include h u v b a in
theorem assigned_radial (k : ℕ) :
    |applySlots d (radialRead k d y) ps z| ≤
      B^k*ratioCost (2^(k+ranks (positions ps))) (k+ranks (positions ps))*norms (positions ps) := by
  rw [slots_eq]
  exact mixed_radial h u v (side true ps) (side false ps) b a (positions ps) 0

end SparseLaw.Slope.LogInsert.Inward
