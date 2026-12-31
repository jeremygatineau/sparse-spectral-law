module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section


/-! # The simplex entropy bound
The competitor has mass one. The tested coordinates may have missing
mass, as in the monomer estimate. The sharp logarithmic bound is
used only with full mass.
-/
noncomputable section
namespace SparseLaw.Slightly
open Real Finset

theorem node_entropy {ι : Type} [Fintype ι] (p f : ι → ℝ)
    (hp : ∀ i, 0 < p i) (h : ∀ i, p i < 1) (hf : ∀ i, 0 ≤ f i)
    (sp : ∑ i, p i ≤ 1) (sf : ∑ i, f i = 1) :
    ∑ i, (f i - p i) * log (p i * (1 - p i)) ≤ ∑ i, -p i * log (p i) := by
  classical
  have l i : 0 < 1 - p i := sub_pos.mpr (h i)
  have b i j : p i * (1 - p i) ≤ 1 - p j := by
    by_cases e : i = j
    · subst j; exact mul_le_of_le_one_left (l i).le (h i).le
    have a := sum_le_sum_of_subset_of_nonneg (f := p) (subset_univ ({i,j} : Finset ι))
      (fun k _ _ => (hp k).le)
    rw [sum_pair e] at a
    linarith [sq_nonneg (p i)]
  let L := fun i => log (p i * (1 - p i))
  have c i : L i ≤ ∑ j, p j * log (1 - p j) := by
    have hi : L i ≤ 0 := log_nonpos (mul_pos (hp i) (l i)).le ((b i i).trans (by linarith [hp i]))
    calc
      L i ≤ (∑ j, p j) * L i := by nlinarith
      _ ≤ _ := by
        rw [sum_mul]
        exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (log_le_log (mul_pos (hp i) (l i)) (b i j)) (hp j).le
  have e := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (c i) (hf i)
  rw [← sum_mul, sf, one_mul] at e
  calc
    _ = (∑ i, f i * L i) - (∑ i, p i * log (1-p i)) + ∑ i, -p i * log (p i) := by
      rw [← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold L
      rw [log_mul (hp i).ne' (l i).ne']
      ring
    _ ≤ _ := add_le_of_nonpos_left (sub_nonpos.mpr e)

/-- The supporting line to log at the uniform mass. -/
lemma entropy_term {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    -t * log t ≤ 1/r-t+t*log r := by
  have b := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (mul_pos hr ht)) ht.le
  rw [log_mul hr.ne' ht.ne', mul_sub, show t*(r*t)⁻¹ = 1/r by field_simp] at b
  linarith

theorem entropy_bound {ι : Type} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) :
    ∑ i, -p i * log (p i) ≤ log (Fintype.card ι) := by
  let _ : Nonempty ι := by
    by_contra! h
    simp at sp
  have hr : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine (sum_le_sum fun i _ => entropy_term hr (hp i)).trans_eq ?_
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, sp, sum_const, card_univ,
    nsmul_eq_mul, mul_one_div, div_self hr.ne']
  ring

/-- The value of a corner exceeds the mean value by at most log 3. -/
lemma corner {p q r s : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (h : p + q + r = 1) (hs : 0 < s)
    (s1 : s ≤ 1 - p) (s2 : s ≤ 1 - q) (s3 : s ≤ 1 - r) :
    Real.log s - (p*Real.log (p*(1-p)) + q*Real.log (q*(1-q)) + r*Real.log (r*(1-r))) ≤ Real.log 3 := by
  have one {t : ℝ} (ht : 0 < t) (l : s ≤ 1 - t) : t*Real.log s - (1/3-t+t*Real.log 3) ≤ t*Real.log (t*(1-t)) := by
    have t1 : 0 < 1 - t := hs.trans_le l
    rw [Real.log_mul ht.ne' t1.ne', mul_add]
    have a := mul_le_mul_of_nonneg_left (Real.log_le_log hs l) ht.le
    linarith [entropy_term (by norm_num : (0:ℝ) < 3) ht]
  have e : Real.log s = p*Real.log s + q*Real.log s + r*Real.log s := by rw [← add_mul, ← add_mul, h, one_mul]
  linarith [one hp s1, one hq s2, one hr s3, congrArg (· * Real.log 3) h]

end SparseLaw.Slightly
