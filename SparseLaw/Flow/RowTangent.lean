module

public import SparseLaw.Flow.TriangleRow
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section


/-! # The entropy of a row lies below its tangent at an interior row

Follow the segment from the interior row to a competitor. The derivative of the
entropy decreases, because two rows have a nonnegative gradient comparison.
The mean value theorem gives the tangent inequality, also at boundary rows. -/
open Real Finset Set
noncomputable section
namespace SparseLaw.Flow
open Slightly

/-- One coordinate's contribution, (1-p) log (1-p) - p log p. -/
def bit (p : ℝ) := negMulLog p - negMulLog (1-p)

/-- Entropy of a row with diagonal s, monomer a and n edges. -/
def rowEntropy (n : ℕ) (s a : ℝ) (f : ℕ → ℝ) :=
  bit s + ∑ i ∈ range n, bit (f i) + 2*negMulLog a

variable {n : ℕ} {r a s b : ℝ} {p f : ℕ → ℝ}

private lemma bit_deriv {p : ℝ} (h : 0 < p) (h' : p < 1) : HasDerivAt bit (-slope p - 2) p := by
  have l := sub_pos.2 h'
  refine ((hasDerivAt_negMulLog h.ne').sub
    ((hasDerivAt_negMulLog l.ne').comp p ((hasDerivAt_id' p).const_sub 1))).congr_deriv ?_
  rw [show slope p = log p + log (1-p) from log_mul h.ne' l.ne']; ring

theorem row_tangent (hr : 0 < r) (ha : 0 < a) (hp : ∀ i ∈ range n, 0 < p i)
    (er : r + a + ∑ i ∈ range n, p i = 1) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hf : ∀ i ∈ range n, 0 ≤ f i) (es : s + b + ∑ i ∈ range n, f i = 1) :
    rowEntropy n s b f + ((s-r)*slope r + ∑ i ∈ range n, (f i-p i)*slope (p i) +
      2*(b-a)*log a) ≤ rowEntropy n r a p := by
  let u := fun (x y t : ℝ) => x + t*(y-x)
  have up {x y t : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (h : 0 ≤ t) (h' : t < 1) : 0 < u x y t := by
    unfold u; nlinarith [mul_nonneg h hy, mul_pos (sub_pos.2 h') hx]
  have ud (x y t : ℝ) : HasDerivAt (u x y) (y-x) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (y-x)).const_add x
  have tot (t : ℝ) : u r s t + u a b t + ∑ i ∈ range n, u (p i) (f i) t = 1 := by
    simp only [u, sum_add_distrib, ← mul_sum, sum_sub_distrib]
    linear_combination (1-t)*er + t*es
  let φ := fun t => rowEntropy n (u r s t) (u a b t) (fun i => u (p i) (f i) t)
  let φ' := fun t => -((s-r)*slope (u r s t) + ∑ i ∈ range n, (f i-p i)*slope (u (p i) (f i) t) +
      2*(b-a)*log (u a b t))
  have cont : Continuous φ := by unfold φ rowEntropy bit u; fun_prop
  have der : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t ht
    have P i (hi : i ∈ range n) := up (hp i hi) (hf i hi) ht.1.le ht.2
    have R := up hr hs ht.1.le ht.2
    have A := up ha hb ht.1.le ht.2
    have S := sum_nonneg fun i hi => (P i hi).le
    have T := tot t
    have d1 := (bit_deriv R (by linarith)).comp t (ud r s t)
    have d2 := HasDerivAt.fun_sum fun i hi => (bit_deriv (P i hi) (by
      linarith [single_le_sum (fun i hi => (P i hi).le) hi])).comp t (ud (p i) (f i) t)
    have d3 := ((hasDerivAt_negMulLog A.ne').comp t (ud a b t)).const_mul 2
    have D := (d1.add d2).add d3
    refine D.congr_deriv ?_
    have e : ∑ i ∈ range n, (-slope (u (p i) (f i) t)-2)*(f i-p i) = -(∑ i ∈ range n,
        (f i-p i)*slope (u (p i) (f i) t)) - 2*(∑ i ∈ range n, f i - ∑ i ∈ range n, p i) := by
      rw [← sum_sub_distrib, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [e]
    linear_combination 2*(er-es)
  obtain ⟨c,hc,E⟩ := exists_hasDerivAt_eq_slope φ φ' one_pos cont.continuousOn der
  have L := (row_lower (n := n) (up hr hs hc.1.le hc.2) hr (up ha hb hc.1.le hc.2) ha
    (fun i hi => up (hp i hi) (hf i hi) hc.1.le hc.2) hp (tot c) er).1
  have K : rowCost (u r s c) (u a b c) (fun i => u (p i) (f i) c) r a p n =
      c*(-φ' c - ((s-r)*slope r + ∑ i ∈ range n, (f i-p i)*slope (p i) + 2*(b-a)*log a)) := by
    have e : ∑ i ∈ range n, gradCost (u (p i) (f i) c) (p i) = c*(∑ i ∈ range n,
        (f i-p i)*slope (u (p i) (f i) c) - ∑ i ∈ range n, (f i-p i)*slope (p i)) := by
      rw [← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun _ _ => by simp only [gradCost, u]; ring
    rw [rowCost, e]
    simp only [gradCost, monoCost, φ', u]
    ring
  rw [K] at L
  have L := nonneg_of_mul_nonneg_right L hc.1
  have e0 : φ 0 = rowEntropy n r a p := by simp [φ, u]
  have e1 : φ 1 = rowEntropy n s b f := by simp [φ, u]
  rw [e0, e1] at E
  linarith

lemma bit_abs {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1) : |bit p| ≤ 1 := by
  have a := negMulLog_le_one_sub_self h
  have b := negMulLog_le_one_sub_self (sub_nonneg.2 h')
  have c := negMulLog_nonneg h h'
  have d := negMulLog_nonneg (sub_nonneg.2 h') (sub_le_self 1 h)
  unfold bit
  rw [abs_le]; constructor <;> linarith

/-- The entropy is at most the number of edges plus three. -/
lemma rowEntropy_le (hs : 0 ≤ s) (hb : 0 ≤ b) (hf : ∀ i ∈ range n, 0 ≤ f i)
    (es : s + b + ∑ i ∈ range n, f i = 1) : rowEntropy n s b f ≤ n+3 := by
  have S := sum_nonneg hf
  have one {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1) : bit p ≤ 1 := (abs_le.1 (bit_abs h h')).2
  have T := sum_le_sum fun i hi => one (hf i hi) (by linarith [single_le_sum hf hi])
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at T
  unfold rowEntropy
  linarith [one hs (by linarith), negMulLog_le_one_sub_self hb]

/-- Merging two coordinates does not increase the entropy. -/
private lemma bit_merge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ 1) :
    bit (x+y) ≤ bit x + bit y := by
  have one {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (e : a + b + c = 1) :
      a*log a ≤ a*log (1-b) + a*log (1-c) := by
    rcases ha.eq_or_lt with rfl | ha
    · simp
    rw [← mul_add, ← log_mul (by linarith) (by linarith)]
    exact mul_le_mul_of_nonneg_left (log_le_log ha (by nlinarith [mul_nonneg hb hc])) ha.le
  have z : 0 ≤ 1-(x+y) := sub_nonneg.2 h
  have a := one hx hy z (by ring)
  have b := one hy hx z (by ring)
  have c := one z hx hy (by ring)
  unfold bit negMulLog
  rw [sub_sub_cancel] at a b
  linarith

/-- The entropy is nonnegative. -/
lemma rowEntropy_nonneg (hs : 0 ≤ s) (hb : 0 ≤ b) (hf : ∀ i ∈ range n, 0 ≤ f i)
    (es : s + b + ∑ i ∈ range n, f i = 1) : 0 ≤ rowEntropy n s b f := by
  have S := sum_nonneg hf
  have G (m : ℕ) (hm : m ≤ n) : bit (b + ∑ i ∈ range m, f i) ≤ bit b + ∑ i ∈ range m, bit (f i) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have k := hf m (mem_range.2 hm)
      have A := sum_nonneg fun i hi => hf i (range_mono (Nat.le_of_succ_le hm) hi)
      have B := sum_le_sum_of_subset_of_nonneg (range_mono hm) fun i hi _ => hf i hi
      rw [sum_range_succ] at B
      rw [sum_range_succ, sum_range_succ, ← add_assoc, ← add_assoc]
      exact (bit_merge (add_nonneg hb A) k (by linarith)).trans
        (add_le_add_left (ih (Nat.le_of_succ_le hm)) _)
  have g := G n le_rfl
  rw [show b + ∑ i ∈ range n, f i = 1-s by linarith] at g
  have e : bit (1-s) = -bit s := by simp [bit]
  have m := negMulLog_nonneg hb (by linarith)
  have m' := negMulLog_nonneg (x := 1-b) (by linarith) (by linarith)
  have k : bit b = negMulLog b - negMulLog (1-b) := rfl
  unfold rowEntropy
  linarith

end SparseLaw.Flow
