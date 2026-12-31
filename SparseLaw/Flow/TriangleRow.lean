module

public import SparseLaw.Flow.Triangle

@[expose] public section


/-! # Comparison at a row

Group the monomer and all edges after the first. Splitting the group
can only increase the cost. The actual monomer has derivative twice
log of its mass and contributes at least the simplex cost. -/
noncomputable section
namespace SparseLaw.Flow
open Slightly Finset

def monoCost (a b : ℝ) := 2*(a-b)*(Real.log a-Real.log b)

private lemma mono_ge {a b : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) : gradCost a b ≤ monoCost a b := by
  unfold gradCost monoCost Slightly.slope
  rw [Real.log_mul ha.ne' (by linarith), Real.log_mul hb.ne' (by linarith)]
  rcases le_total a b with h | h
  · nlinarith [Real.log_le_log ha h,
      Real.log_le_log (sub_pos.mpr hb') (sub_le_sub_left h 1)]
  · nlinarith [Real.log_le_log hb h,
      Real.log_le_log (sub_pos.mpr ha') (sub_le_sub_left h 1)]

variable {p q : ℕ → ℝ} {a b r s : ℝ} {n : ℕ}

private lemma grad_group (ha : 0 < a) (hb : 0 < b) (hp : ∀ i ∈ range n, 0 < p i)
    (hq : ∀ i ∈ range n, 0 < q i) (ha' : a + ∑ i ∈ range n, p i < 1)
    (hb' : b + ∑ i ∈ range n, q i < 1) :
    gradCost (a + ∑ i ∈ range n, p i) (b + ∑ i ∈ range n, q i) ≤
      gradCost a b + ∑ i ∈ range n, gradCost (p i) (q i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc] at ha' hb'
    rw [sum_range_succ, sum_range_succ, sum_range_succ, ← add_assoc, ← add_assoc, ← add_assoc]
    have P := hp n (by simp)
    have Q := hq n (by simp)
    have A i hi := hp i (range_mono (Nat.le_succ n) hi)
    have B i hi := hq i (range_mono (Nat.le_succ n) hi)
    exact (split_grad (add_pos_of_pos_of_nonneg ha (sum_nonneg fun i hi => (A i hi).le)) P ha'
      (add_pos_of_pos_of_nonneg hb (sum_nonneg fun i hi => (B i hi).le)) Q hb').trans
        (add_le_add_left (ih A B (by linarith) (by linarith)) _)

def rowCost (r a : ℝ) (p : ℕ → ℝ) (s b : ℝ) (q : ℕ → ℝ) (n : ℕ) :=
  gradCost r s + monoCost a b + ∑ i ∈ range n, gradCost (p i) (q i)

/-- Nonnegativity and the lower bound at degree two. -/
lemma row_lower (hr : 0 < r) (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (hp : ∀ i ∈ range n, 0 < p i) (hq : ∀ i ∈ range n, 0 < q i)
    (er : r+a+∑ i ∈ range n, p i = 1) (es : s+b+∑ i ∈ range n, q i = 1) :
    0 ≤ rowCost r a p s b q n ∧ (n = 2 →
      Inside (r,p 0) ∧ Inside (s,q 0) ∧ triCost (r,p 0) (s,q 0) ≤ rowCost r a p s b q n) := by
  have m := mono_ge ha (by linarith [sum_nonneg (s := range n) (fun i h => (hp i h).le)])
    hb (by linarith [sum_nonneg (s := range n) (fun i h => (hq i h).le)])
  constructor
  · have g := grad_group ha hb hp hq (by linarith) (by linarith)
    rw [show a+∑ i ∈ range n, p i = 1-r by linarith,
      show b+∑ i ∈ range n, q i = 1-s by linarith] at g
    have e : gradCost (1-r) (1-s) = -gradCost r s := by
      simp only [gradCost, Slightly.slope, sub_sub_cancel, mul_comm (1-r) r, mul_comm (1-s) s]
      ring
    unfold rowCost
    linarith
  · rintro rfl
    have p0 := hp 0 (by simp)
    have p1 := hp 1 (by simp)
    have q0 := hq 0 (by simp)
    have q1 := hq 1 (by simp)
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, rowCost, Inside, triCost, rest] at er es ⊢
    refine ⟨⟨hr,p0,by linarith⟩,⟨hs,q0,by linarith⟩,?_⟩
    rw [show 1-r-p 0 = a+p 1 by linarith, show 1-s-q 0 = b+q 1 by linarith]
    linarith [split_grad ha p1 (by linarith) hb q1 (by linarith)]

end SparseLaw.Flow
