module

public import SparseLaw.Slope.PoissonReadInt

@[expose] public section


/-! # A common bound at fixed geometric length for differentiating the inserted marks -/
open MeasureTheory Real
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Weak Chart
variable {d B q y : ℝ} {n k : ℕ}

def lengthBound (n k : ℕ) (d B q r s : ℝ) (ps : List Slot) :=
  let M := logCost (n+1) d B q r s
  B^k*(2^(n+1)*(chainCost M (n+1)*M))*norms (positions ps)

lemma fixed_bound (h : 1 < d) (p : 0 < q) (b : 0 < B) (a : interior d B q y)
    (ps : List Slot) (l : 1 ≤ k+ranks (positions ps)) (t : k+ranks (positions ps) ≤ n+2)
    (f : UnitTest n) (r s : ℝ) {z : Sums} (u : 0 ≤ z.1) (v : 0 ≤ z.2) :
    |applySlots d (logRead f.k.val k d r s y) ps z| ≤ lengthBound n k d B q r s ps := by
  have dp := zero_lt_one.trans h
  have w : (∀ x, 0 < pile d z.1 (side true ps) x) ∨ (∀ x, pile d z.1 (side true ps) x = 0) := by
    rcases (side true ps).eq_empty_or_nonempty with e|e
    · rcases u.eq_or_lt with m|m
      · right; simp [pile,e,← m]
      left; simpa [pile,e]
    left
    intro x
    exact add_pos_of_nonneg_of_pos u (Finset.sum_pos (fun i _ => div_pos (exp_pos _) dp) e)
  rw [slots_eq]
  rcases w with w|w
  · simp only [logRead,filled,(w _).ne',↓reduceIte]
    exact mixed_insert b a (mixed_test h p u v (side true ps) (side false ps) w (n+1) r s _ f.unit)
      (positions ps) l t 0
  simp only [logRead,filled,w,↓reduceIte,insert_zero,abs_zero]
  have c : 0 ≤ logCost (n+1) d B q r s := by
    unfold logCost lengthCost
    have := ratio_nn zero_le_one (n+1)
    have := ratio_nn (by positivity : 0 ≤ (2:ℝ)^(n+1+1)) (n+1)
    positivity
  have := norms_nn (positions ps)
  have := chain_nn (M := logCost (n+1) d B q r s) (n+1)
  unfold lengthBound
  dsimp
  positivity

end SparseLaw.Slope.LogInsert.Inward
