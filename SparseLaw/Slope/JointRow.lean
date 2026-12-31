module

public import SparseLaw.Slope.JointCharge
public import SparseLaw.Slope.StrongTriple

@[expose] public section


/-! # A row at zero width

Zeros agree coordinate by coordinate. Splitting off a common zero has
no cost. The two orientations have opposite diagonal terms, so only
integrability of the cut terms will be needed.
-/
open MeasureTheory Set Finset
open Real (log log_div log_mul)
open scoped NNReal
noncomputable section
namespace SparseLaw.Slope.Joint
open Flow (gradCost split_grad sum_skip rest Inside triCost)

private lemma group {n : ℕ} {p q : ℕ → ℝ} (h : ∀ i ∈ range n,
    0 ≤ p i ∧ 0 ≤ q i ∧ (p i = 0 ↔ q i = 0))
    (u : ∑ i ∈ range n, p i < 1) (v : ∑ i ∈ range n, q i < 1) :
    gradCost (∑ i ∈ range n, p i) (∑ i ∈ range n, q i) ≤
      ∑ i ∈ range n, gradCost (p i) (q i) := by
  induction n with
  | zero => simp [gradCost]
  | succ n ih =>
    have j i hi := h i (range_mono (Nat.le_succ n) hi)
    have r := sum_nonneg (s := range n) (fun i hi => (j _ hi).1)
    have s := sum_nonneg (s := range n) (fun i hi => (j _ hi).2.1)
    obtain ⟨a,b,c⟩ := h n (by simp)
    rw [sum_range_succ] at u v
    rw [sum_range_succ,sum_range_succ,sum_range_succ]
    have l := ih j (by linarith) (by linarith)
    rcases a.eq_or_lt with e|e
    · simp only [← e,c.mp e.symm,add_zero]
      simpa [gradCost] using l
    have g : 0 < q n := b.lt_of_ne (fun z => e.ne' (c.mpr z.symm))
    have z : (∑ i ∈ range n, p i) = 0 ↔ (∑ i ∈ range n, q i) = 0 := by
      rw [sum_eq_zero_iff_of_nonneg (fun i hi => (j i hi).1),
        sum_eq_zero_iff_of_nonneg (fun i hi => (j i hi).2.1)]
      exact forall_congr' fun i => forall_congr' fun hi => (j i hi).2.2
    rcases r.eq_or_lt with k|k
    · rw [← k,z.mp k.symm,zero_add,zero_add]
      rw [← k,z.mp k.symm] at l
      simp [gradCost] at l
      linarith [show 0 ≤ ∑ i ∈ range n, gradCost (p i) (q i) from by simpa [gradCost] using l]
    exact (split_grad k e u (s.lt_of_ne (fun i => k.ne' (z.mpr i.symm))) g v).trans
      (add_le_add l le_rfl)

lemma simplex {n : ℕ} {p q : ℕ → ℝ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : ∀ i ∈ range n, 0 ≤ p i ∧ 0 ≤ q i ∧ (p i = 0 ↔ q i = 0))
    (u : r+∑ i ∈ range n, p i = 1) (v : s+∑ i ∈ range n, q i = 1) :
    0 ≤ gradCost r s + ∑ i ∈ range n, gradCost (p i) (q i) := by
  have l := group h (by linarith) (by linarith)
  have e (x : ℝ) : Slightly.slope (1-x) = Slightly.slope x := by simp [Slightly.slope,mul_comm]
  rw [show (∑ i ∈ range n, p i) = 1-r by linarith,
    show (∑ i ∈ range n, q i) = 1-s by linarith,gradCost,e,e] at l
  unfold gradCost
  unfold gradCost at l
  linarith

variable {d : ℝ≥0} {q : ℝ} {w : Star} {f : Mark → ℝ}
def den (d : ℝ≥0) (q : ℝ) (f : Mark → ℝ) (w : Star) :=
  q + total d f w.1 * total d f w.2
def diag (d : ℝ≥0) (q : ℝ) (f : Mark → ℝ) (w : Star) := q / den d q f w
def edge (d : ℝ≥0) (q : ℝ) (f : Mark → ℝ) (w : Star) (i : ℕ) :=
  f (w.1.2 i) * total d f w.2 / (d*den d q f w)
def row (d : ℝ≥0) (q : ℝ) (w : Star) :=
  gradCost (diag d q Prod.fst w) (diag d q Prod.snd w) +
    ∑ i ∈ range w.1.1, gradCost (edge d q Prod.fst w i) (edge d q Prod.snd w i)

structure Data (d : ℝ≥0) (q : ℝ) (f : Mark → ℝ) (w : Star) : Prop where
  out : ∀ i, 0 ≤ f (w.1.2 i)
  first : 0 ≤ total d f w.1
  second : 0 ≤ total d f w.2
  dp : 0 < (d:ℝ)
  qp : 0 < q

lemma ValidRoot.data (h : ValidRoot w) (hd : 0 < (d:ℝ)) (hq : 0 < q) :
    Data d q Prod.fst w ∧ Data d q Prod.snd w :=
  ⟨⟨fun i => (h.1 i).1,(h.1.total_good hd).1,(h.2.total_good hd).1,hd,hq⟩,
   ⟨fun i => (h.1 i).2.1,(h.1.total_good hd).2.1,(h.2.total_good hd).2.1,hd,hq⟩⟩

namespace Data
variable (h : Data d q f w)
include h
lemma positive : 0 < den d q f w := add_pos_of_pos_of_nonneg h.qp (mul_nonneg h.first h.second)
lemma dg : 0 < diag d q f w := div_pos h.qp h.positive
lemma en (i : ℕ) : 0 ≤ edge d q f w i :=
  div_nonneg (mul_nonneg (h.out i) h.second) (mul_pos h.dp h.positive).le

lemma budget : diag d q f w + ∑ i ∈ range w.1.1, edge d q f w i = 1 := by
  simp only [edge,← sum_div,← sum_mul,diag]
  have e : ∑ i ∈ range w.1.1, f (w.1.2 i) = total d f w.1*d := (div_mul_cancel₀ _ h.dp.ne').symm
  rw [e]
  have i := h.positive
  have j := h.dp
  field_simp
  unfold den
  ring

omit h in
lemma split {i : ℕ} (hi : i ∈ range w.1.1) :
    den d q f (cut w i).1 + f (w.1.2 i)/d * total d f w.2 = den d q f w := by
  have e : total d f (cut w i).1.1 + f (w.1.2 i)/d = total d f w.1 := by
    unfold total
    rw [← add_div]
    exact congrArg (· / (d:ℝ)) (sum_skip (fun j => f (w.1.2 j)) (mem_range.mp hi))
  change q + total d f (cut w i).1.1*total d f w.2 + _ = _
  rw [add_assoc,← add_mul,e]
  rfl

lemma old (i : ℕ) : 0 < den d q f (cut w i).1 := by
  have e : 0 ≤ total d f (cut w i).1.1 :=
    div_nonneg (sum_nonneg fun j _ => h.out (Flow.skip i j)) h.dp.le
  exact add_pos_of_pos_of_nonneg h.qp (mul_nonneg e h.second)

lemma ratio {i : ℕ} (hi : i ∈ range w.1.1) :
    occ d (f (w.1.2 i)) (field d q f (cut w i).1) = edge d q f w i := by
  have u := h.old i
  have j := h.positive
  have a := h.dp
  have b := h.out i
  have v := h.second
  change occ d (f (w.1.2 i)) (total d f w.2 / den d q f (cut w i).1) = _
  unfold occ edge
  have c : 0 < (d:ℝ) + f (w.1.2 i)*(total d f w.2 / den d q f (cut w i).1) := by positivity
  rw [div_eq_div_iff c.ne' (mul_pos a j).ne',← Data.split (d := d) (q := q) (w := w) (f := f) hi]
  field_simp

lemma diag_grad (u : 0 < total d f w.1) (v : 0 < total d f w.2) :
    Slightly.slope (diag d q f w) = log q + log (total d f w.1) - log (total d f w.2) +
      2*log (field d q f w) := by
  have e : 1 - diag d q f w = total d f w.1*total d f w.2/den d q f w := by
    unfold diag
    have j := h.positive
    field_simp
    unfold den
    ring
  rw [Slightly.slope,e,log_mul h.dg.ne' (div_pos (mul_pos u v) h.positive).ne',
    diag,log_div h.qp.ne' h.positive.ne',log_div (mul_pos u v).ne' h.positive.ne',
    log_mul u.ne' v.ne']
  change _ = _ + 2*log (total d f w.2 / den d q f w)
  rw [log_div v.ne' h.positive.ne']
  ring

lemma edge_grad {i : ℕ} (hi : i ∈ range w.1.1) (p : 0 < f (w.1.2 i))
    (v : 0 < total d f w.2) :
    Slightly.slope (edge d q f w i) = log (f (w.1.2 i)) - log (d:ℝ) -
      log (field d q f (cut w i).1) + 2*log (field d q f w) := by
  have e : 1 - edge d q f w i = den d q f (cut w i).1 / den d q f w := by
    have a := h.dp
    have j := h.positive
    have k := Data.split (d := d) (q := q) (w := w) (f := f) hi
    unfold edge
    field_simp at k ⊢
    nlinarith only [k]
  have b := mul_pos p v
  have j := mul_pos h.dp h.positive
  have l := h.old i
  rw [Slightly.slope,e,edge,log_mul (div_pos b j).ne' (div_pos l h.positive).ne',
    log_div b.ne' j.ne',log_mul p.ne' v.ne',log_mul h.dp.ne' h.positive.ne',
    log_div l.ne' h.positive.ne']
  change _ = _ - log (total d f w.2 / den d q f (cut w i).1) + 2*log (total d f w.2 / den d q f w)
  rw [log_div v.ne' l.ne',log_div v.ne' h.positive.ne']
  ring

end Data

lemma row_nn (w : Star) (h : ValidRoot w) (hd : 0 < (d:ℝ)) (hq : 0 < q) :
    0 ≤ row d q w := by
  obtain ⟨a,b⟩ := h.data hd hq
  refine simplex a.dg b.dg (fun i _ => ⟨a.en i,b.en i,?_⟩) a.budget b.budget
  simp only [edge,div_eq_zero_iff,mul_eq_zero,hd.ne',a.positive.ne',b.positive.ne',
    (h.1 i).2.2,(h.2.total_good hd).2.2]

end SparseLaw.Slope.Joint
