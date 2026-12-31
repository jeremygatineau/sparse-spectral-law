module

public import SparseLaw.Slope.TaylorLawTravel

@[expose] public section


/-! # Divided differences of mixed reads at moving inputs -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Nodes
open Weak

variable {S I : Set ℝ} {J : Read} {N a k : ℕ} {M C D x z : ℝ}
    {P : ℝ → LogProb} {s : Slots} {xs : List ℝ}

def cost (C M : ℝ) : ℕ → ℝ
  | 0 => C
  | k+1 => cost C M k + (k+1:ℝ)*(cost C M k*M)

lemma cost_nn (p : 0 ≤ C) (q : 0 ≤ M) (k : ℕ) : 0 ≤ cost C M k := by
  induction k with
  | zero => exact p
  | succ k ih => rw [cost]; positivity

lemma law_bound (h : Mixed J N I C) (u : Controls J N I k M D) (d : 0 ≤ D) (_m : 0 ≤ M)
    (X : Axis I S) (p : Good M (k+1) S P)
    (l : a+used s+2*(k+1) ≤ N) (v : Valid S (z::xs) x) (r : xs.length = k) :
    |dd xs (alongLaw J a X.val P s z 1) x - dd xs (alongLaw J a X.val P s z 0) x| ≤
      (k+1:ℝ)*(D*M*size s) := by
  apply travel_bound (F := fun t => dd xs (alongLaw J a X.val P s z t) x) (law_deriv h X (by omega) v)
  intro t j
  have e := law_error h u d X (p.lower (by omega) le_rfl) l v r.le t j
  have w : ‖dd xs (alongD J a X.val P s z t x) x‖ ≤ D*M*size s := by
    have b : Controls J N I 0 M D := fun Y H zs y h => u Y H zs y (by omega)
    exact extra_bound h b d (X.freeze v.1)
      ((p.blend (P z) j).lower (by omega) sdiff_subset)
      (p.lower (by omega) le_rfl) (by omega) v (ys := []) (y := x) le_rfl v.2.last
  rw [r] at e
  rw [add_mul,one_mul]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add e w)

theorem controls (h : Mixed J N I C) (c : Convex ℝ I) (b : 0 ≤ C)
    (m : 0 ≤ M) (k : ℕ) : Controls J N I k M (cost C M k) := by
  induction k with
  | zero =>
    intro S X P xs x w v p a s j l
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero w)
    simpa only [dd_nil,List.length_nil,mul_zero,add_zero,cost] using
      h.bound a _ (X.inside v) (P x) s (by simpa using j) (by simpa using l)
  | succ k ih =>
    intro S X P xs x w v p a s j l
    have d := cost_nn b m k
    rcases w.eq_or_lt with r|r
    · cases xs with
      | nil => simp at r
      | cons z ys =>
        simp only [List.length_cons,Nat.succ.injEq] at r
        rw [List.length_cons,r] at l p
        rw [split]
        have A := price_bound h ih c X (p.lower (by omega) le_rfl)
          (s := s) (a := a) (by omega) v r.le
        have B := law_bound h ih d m X p l v r
        refine ((abs_add_le _ _).trans (add_le_add A B)).trans_eq ?_
        rw [cost]
        ring
    refine (ih X P xs x (by omega) v p a s j l).trans ?_
    rw [cost]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (size_nn _)

end SparseLaw.Slope.LogInsert.Nodes
