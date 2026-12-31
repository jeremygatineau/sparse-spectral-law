module

public import SparseLaw.Slope.StarOdds

@[expose] public section


/-! # Two comparisons differing by one deterministic shift

Only the triple at the first price needs a compact restriction. The
second triple may approach the boundary of the simplex.
-/
open MeasureTheory Filter Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.StarBound
open Stationary Flow Stars Shared

def clip (a : ℝ) := min 1 (a^2)
lemma clip_sub (a b : ℝ) : clip (a-b) ≤ 2*clip a + 2*clip b := by
  unfold clip
  rcases le_total 1 (a^2) with u|u
  · rw [min_eq_left u]
    linarith [min_le_left (1:ℝ) ((a-b)^2),le_min zero_le_one (sq_nonneg b)]
  rcases le_total 1 (b^2) with v|v
  · rw [min_eq_left v]
    linarith [min_le_left (1:ℝ) ((a-b)^2),le_min zero_le_one (sq_nonneg a)]
  rw [min_eq_right u,min_eq_right v]
  exact (min_le_right ..).trans (by nlinarith [sq_nonneg (a+b)])

variable {d : ℝ≥0} {q : Fin 2 → Price} {z : Triple Mark} {D l a b : ℝ}

lemma point (hd : 1 < (d:ℝ)) (u : (d:ℝ) ≤ D) (L : l ≤ q 0) (k : 0 < a) (p : 0 < l)
    (h : live z) (e : box a b z) :
    (floorBound D l a b)^3/216 * clip (odds d q 0 z-odds d q 1 z) ≤ cost d q (0,z) := by
  have x := row_inside (zero_lt_one.trans hd) q 0 h
  have y := row_inside (zero_lt_one.trans hd) q 1 h
  obtain ⟨j,m,n⟩ := row_bound hd u L k h e
  exact (triple_log_odds x y (floor_pos p k (e.1.1.trans e.1.2) (hd.trans_le u)) j m n).trans_eq
    (loss_eq x y).symm

def rate (D l a b : ℝ) := (floorBound D l a b)^3/432

lemma shifted_point (hd : 1 < (d:ℝ)) (u : (d:ℝ) ≤ D) (L : l ≤ q 0) (k : 0 < a) (p : 0 < l)
    (h : live z) (e : box a b z) (v : box a b (shift d q z)) :
    rate D l a b * clip ((jumps d:ℝ)*log ((q 0:ℝ)/(q 1:ℝ))) ≤
      cost d q (0,z) + cost d q (0,shift d q z) := by
  let X := odds d q 0 z-odds d q 1 z
  let Y := odds d q 0 (shift d q z)-odds d q 1 (shift d q z)
  have A := point hd u L k p h e
  have B := point hd u L k p (h.shifted (zero_lt_one.trans hd) q) v
  have c := floor_pos p k (e.1.1.trans e.1.2) (hd.trans_le u)
  have w : 0 ≤ rate D l a b := by unfold rate; positivity
  have j : (jumps d:ℝ)*log ((q 0:ℝ)/(q 1:ℝ)) = Y-X := by
    unfold Y X
    rw [odds_shift (zero_lt_one.trans hd) q 0 h,odds_shift (zero_lt_one.trans hd) q 1 h,
      log_div (q 0).2.1.ne' (q 1).2.1.ne']
    ring
  rw [j]
  refine (mul_le_mul_of_nonneg_left (clip_sub Y X) w).trans ?_
  unfold rate Y X
  linarith only [A,B]

lemma log_range {l p q : ℝ} (h : 0 < l) (i : l ≤ p) (j : p ≤ q) (k : q ≤ 1) :
    q-p ≤ log (q/p) ∧ log (q/p) ≤ (q-p)/l := by
  have a := h.trans_le i
  have b := a.trans_le j
  constructor
  · calc
      q-p ≤ (q-p)/q := le_div_self (sub_nonneg.mpr j) b k
      _ = 1-p/q := by rw [sub_div,div_self b.ne']
      _ ≤ _ := by
        have z := log_le_sub_one_of_pos (div_pos a b)
        rw [log_div a.ne' b.ne'] at z
        rw [log_div b.ne' a.ne']
        linarith
  · calc
      _ ≤ q/p-1 := log_le_sub_one_of_pos (div_pos b a)
      _ = (q-p)/p := by rw [sub_div,div_self a.ne']
      _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr j) h i

lemma detect {x y M : ℝ} (hd : 1 < (d:ℝ)) (p : 0 < l) (h : l ≤ q 1)
    (j : (q 0:ℝ)-(q 1:ℝ) = ((d:ℝ)-1)*(y-x)) (k : x ≤ y) (b : y-x ≤ M) :
    (y-x)^2 / max 1 (M^2) ≤ clip ((jumps d:ℝ)*log ((q 0:ℝ)/(q 1:ℝ))) ∧
      log ((q 0:ℝ)/(q 1:ℝ)) ≤ ((d:ℝ)-1)*(y-x)/l := by
  have a := sub_nonneg.mpr k
  have c : (q 1:ℝ) ≤ q 0 := sub_nonneg.mp ((mul_nonneg (sub_pos.mpr hd).le a).trans j.ge)
  obtain ⟨r,t⟩ := log_range p h c (q 0).2.2.le
  rw [j] at r t
  have U : y-x ≤ (jumps d:ℝ)*log ((q 0:ℝ)/(q 1:ℝ)) := by
    have V := mul_le_mul_of_nonneg_right (steps hd).1 a
    exact le_trans (by linarith only [V]) (mul_le_mul_of_nonneg_left r (Nat.cast_nonneg _))
  refine ⟨le_min ?_ ?_,t⟩
  · exact div_le_one_of_le₀ ((pow_le_pow_left₀ a b 2).trans (le_max_right _ _)) (by positivity)
  exact (div_le_self (sq_nonneg _) (le_max_left _ _)).trans (pow_le_pow_left₀ a U 2)

end SparseLaw.Slope.Survival.StarBound
