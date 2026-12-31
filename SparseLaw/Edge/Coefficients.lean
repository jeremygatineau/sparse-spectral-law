module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section


/-! The coefficients of the edge expansion, from d alone.

At q = 1 - h the normalized solution has the moments A k = E s^k, the mixed kernels
K a b j = E t^a s^b/(q + δ s t)^j and the scale u = δ/h. The Taylor series of these functions of h
satisfy the algebraic identities of `EdgeSystem`. The recursion `EdgeRecursion` is the coefficient
form of these identities. It is well founded, because each coefficient uses lower degrees or lower
indices. So it determines the series (`EdgeSystem.coefficients`), and the tail
1 - F(1-h) = h u K 1 1 1 has the coefficients `edgeCoefficient d` (`EdgeSystem.tail`). -/

namespace SparseLaw.Stationary
noncomputable section

/-! ## The recursion -/

namespace EdgeRecursion

private lemma lex {a b c a' b' c' : ℕ} (H : a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ c < c')) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (a,b,c) (a',b',c') := by
  rcases H with H | ⟨rfl, H | ⟨rfl, H⟩⟩
  · exact Prod.Lex.left _ _ H
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ H)
  · exact Prod.Lex.right _ (Prod.Lex.right _ H)

/- The transcription of numerics/edge_coefficients.py. The order is lexicographic in
(degree, stage, index): corrections at degree n use only lower degrees and smaller j;
a moment or kernel at degree n uses corrections at degree n and moments of lower
index; the scale at degree n uses kernels of degree at most n. -/
mutual
/-- `correction d a b j n` is the coefficient of hⁿ in K a b j − A a · A b. -/
def correction (d : ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ
  | _, _, 0, _ => 0
  | _, _, _+1, 0 => 0
  | a, b, j+1, n+1 => correction d a b j (n+1) + kernel d a b (j+1) n -
      ∑ r : Fin (n+1), scale d r * kernel d (a+1) (b+1) (j+1) (n-r)
termination_by _ _ j n => (n, 0, j)
decreasing_by
  all_goals exact lex (by omega)

/-- The coefficient of hⁿ in the normalized kernel K a b j. -/
def kernel (d : ℝ) (a b j n : ℕ) : ℝ :=
  ∑ i : Fin (n+1), moment d a i * moment d b (n-i) + correction d a b j n
termination_by (n, 1, 2 * max a b + 2)
decreasing_by
  all_goals exact lex (by omega)

/-- The coefficient of hⁿ in the normalized moment A j. -/
def moment (d : ℝ) : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | 1, n => if n = 0 then 1 else 0
  | k+2, n => (∑ i : Fin (k+1), ∑ r : Fin (n+1), ((k+1).choose i : ℝ) / d^(i:ℕ) *
      kernel d 0 (i+1) (i+1) r * moment d (k+1-i) (n-r) +
      correction d 0 (k+2) (k+2) n / d^(k+1)) / (1 - 1/d^(k+1))
termination_by j n => (n, 1, 2 * j + 1)
decreasing_by
  all_goals exact lex (by omega)

/-- The coefficient of hⁿ in u = m²/h. -/
def scale (d : ℝ) (n : ℕ) : ℝ :=
  ((if n = 0 then 1 else 0) - ∑ i : Fin n, scale d i * kernel d 1 2 1 (n-i)) /
    kernel d 1 2 1 0
termination_by (n, 2, 0)
decreasing_by
  all_goals exact lex (by omega)
end

variable (d : ℝ)

lemma correction_zero_left (a b n : ℕ) : correction d a b 0 n = 0 := by
  rw [correction]

lemma correction_zero_right (a b j : ℕ) : correction d a b j 0 = 0 := by
  cases j <;> rw [correction]

lemma correction_succ_succ (a b j n : ℕ) :
    correction d a b (j+1) (n+1) = correction d a b j (n+1) + kernel d a b (j+1) n -
      ∑ r ∈ Finset.range (n+1), scale d r * kernel d (a+1) (b+1) (j+1) (n-r) := by
  rw [correction, Finset.sum_range]

lemma kernel_eq (a b j n : ℕ) : kernel d a b j n =
    ∑ i ∈ Finset.range (n+1), moment d a i * moment d b (n-i) + correction d a b j n := by
  rw [kernel, Finset.sum_range]

lemma moment_zero (n : ℕ) : moment d 0 n = if n = 0 then 1 else 0 := by
  rw [moment]

lemma moment_one (n : ℕ) : moment d 1 n = if n = 0 then 1 else 0 := by
  rw [moment]

lemma moment_succ_succ (k n : ℕ) : moment d (k+2) n =
    (∑ i ∈ Finset.range (k+1), ∑ r ∈ Finset.range (n+1), ((k+1).choose i : ℝ) / d^i *
      kernel d 0 (i+1) (i+1) r * moment d (k+1-i) (n-r) +
      correction d 0 (k+2) (k+2) n / d^(k+1)) / (1 - 1/d^(k+1)) := by
  rw [moment, Finset.sum_range]
  simp only [Finset.sum_range]

lemma scale_eq (n : ℕ) : scale d n =
    ((if n = 0 then 1 else 0) - ∑ i ∈ Finset.range n, scale d i * kernel d 1 2 1 (n-i)) /
      kernel d 1 2 1 0 := by
  rw [scale, Finset.sum_range]

lemma kernel_zero_left (b j n : ℕ) :
    kernel d 0 b j n = moment d b n + correction d 0 b j n := by
  rw [kernel_eq, Finset.sum_eq_single 0]
  · simp [moment_zero]
  · intro i _ hi; simp [moment_zero, hi]
  · simp

lemma kernel_one_two_zero (hd : 1 < d) : kernel d 1 2 1 0 = d / (d-1) := by
  have h0 : d ≠ 0 := by positivity
  have h1 : d - 1 ≠ 0 := sub_ne_zero.mpr hd.ne'
  rw [kernel_eq, correction_zero_right]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, add_zero]
  rw [show moment d 2 0 = _ from moment_succ_succ d 0 0]
  simp [moment_one, kernel_zero_left, correction_zero_right]
  field_simp

end EdgeRecursion

open EdgeRecursion in
/-- The coefficients of 1 − F(1 − h), from d alone: the tail is h·u·K 1 1 1. -/
def edgeCoefficient (d : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => ∑ i ∈ Finset.range (n+1), scale d i * kernel d 1 1 1 (n-i)

open EdgeRecursion in
/-- The convolution that defines the coefficients of positive degree. -/
lemma edgeCoefficient_succ (d : ℝ) (n : ℕ) : edgeCoefficient d (n+1) =
    ∑ i ∈ Finset.range (n+1), scale d i * kernel d 1 1 1 (n-i) := rfl

/-! ## Uniqueness of the series -/

open PowerSeries

/-- The identities between the Taylor series in h of the scale u, the moments A and the kernels K. -/
structure EdgeSystem (d : ℝ) (u : ℝ⟦X⟧) (A : ℕ → ℝ⟦X⟧) (K : ℕ → ℕ → ℕ → ℝ⟦X⟧) : Prop where
  zero : A 0 = 1
  one : A 1 = 1
  base : ∀ a b, K a b 0 = A a * A b
  step : ∀ a b j, K a b (j+1) = K a b j + X * (K a b (j+1) - u * K (a+1) (b+1) (j+1))
  mecke : ∀ k, A (k+1) =
    ∑ i ∈ Finset.range (k+1), C ((k.choose i : ℝ) / d^i) * (K 0 (i+1) (i+1) * A (k-i))
  balance : u * K 1 2 1 = 1

namespace EdgeSystem
variable {d : ℝ} {u : ℝ⟦X⟧} {A : ℕ → ℝ⟦X⟧} {K : ℕ → ℕ → ℕ → ℝ⟦X⟧}
open EdgeRecursion

private lemma coeff_mul' (n : ℕ) (f g : ℝ⟦X⟧) :
    coeff n (f * g) = ∑ i ∈ Finset.range (n+1), coeff i f * coeff (n-i) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- The recursion gives the coefficients of u, of every kernel and of every moment. -/
theorem coefficients (S : EdgeSystem d u A K) (hd : 1 < d) (n : ℕ) :
    coeff n u = scale d n ∧ (∀ a b j, coeff n (K a b j) = kernel d a b j n) ∧
      ∀ k, coeff n (A k) = moment d k n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  have D (a b j : ℕ) : coeff n (K a b j) = coeff n (A a * A b) + correction d a b j n := by
    induction j with
    | zero => rw [S.base, correction_zero_left, add_zero]
    | succ j ihj =>
      rw [S.step, map_add, ihj, add_assoc]
      congr 1
      cases n with
      | zero => simp [correction_zero_right]
      | succ n =>
        rw [coeff_succ_X_mul, map_sub, coeff_mul', correction_succ_succ, (ih n (by omega)).2.1,
          ← add_sub_assoc]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have := Finset.mem_range.mp hi
        rw [(ih i (by omega)).1, (ih (n-i) (by omega)).2.1]
  have V (k : ℕ) : coeff n (A k) = moment d k n := by
    induction k using Nat.strongRecOn with
    | ind k prev =>
    match k, prev with
    | 0, _ => rw [S.zero, coeff_one, moment_zero]
    | 1, _ => rw [S.one, coeff_one, moment_one]
    | k+2, prev =>
      have hc : 0 < 1 - 1/d^(k+1) := sub_pos.mpr
        ((div_lt_one (by positivity)).mpr (one_lt_pow₀ hd (by omega)))
      have top := D 0 (k+2) (k+2)
      rw [S.zero, one_mul] at top
      have low : ∀ i ∈ Finset.range (k+1), coeff n (C (((k+1).choose i : ℝ) / d^i) *
          (K 0 (i+1) (i+1) * A (k+1-i))) = ∑ r ∈ Finset.range (n+1), ((k+1).choose i : ℝ) / d^i *
          kernel d 0 (i+1) (i+1) r * moment d (k+1-i) (n-r) := fun i hi => by
        have hi := Finset.mem_range.mp hi
        rw [coeff_C_mul, coeff_mul', Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr := Finset.mem_range.mp hr
        have M : coeff r (K 0 (i+1) (i+1)) = kernel d 0 (i+1) (i+1) r := by
          rcases (Nat.lt_succ_iff.mp hr).lt_or_eq with h | rfl
          · exact (ih r h).2.1 _ _ _
          · rw [D, S.zero, one_mul, prev _ (by omega), kernel_zero_left]
        have N : coeff (n-r) (A (k+1-i)) = moment d (k+1-i) (n-r) := by
          rcases (Nat.sub_le n r).lt_or_eq with h | h
          · exact (ih _ h).2.2 _
          · rw [h, prev _ (by omega)]
        rw [M, N, mul_assoc]
      have e := congrArg (coeff n) (S.mecke (k+1))
      rw [map_sum, Finset.sum_range_succ, Finset.sum_congr rfl low, Nat.sub_self, S.zero, mul_one,
        Nat.choose_self, coeff_C_mul, top] at e
      rw [moment_succ_succ, eq_div_iff hc.ne']
      push_cast at e
      linear_combination e
  have W (a b j : ℕ) : coeff n (K a b j) = kernel d a b j n := by
    rw [D, coeff_mul', kernel_eq]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    have M (i) (hi : i ≤ n) (k) : coeff i (A k) = moment d k i :=
      hi.lt_or_eq.elim (fun h => (ih i h).2.2 k) fun h => h ▸ V k
    rw [M _ (by omega), M _ (by omega)]
  have below {i : ℕ} (hi : i ≤ n) : coeff i (K 1 2 1) = kernel d 1 2 1 i :=
    hi.lt_or_eq.elim (fun h => (ih i h).2.1 _ _ _) fun h => h ▸ W _ _ _
  refine ⟨?_, W, V⟩
  have he : kernel d 1 2 1 0 ≠ 0 := by
    rw [kernel_one_two_zero d hd]
    exact div_ne_zero (by positivity) (sub_pos.mpr hd).ne'
  have e := congrArg (coeff n) S.balance
  rw [coeff_mul', Finset.sum_range_succ, Nat.sub_self, coeff_one, below n.zero_le,
    Finset.sum_congr rfl fun i hi => by
      rw [(ih i (Finset.mem_range.mp hi)).1, below (n.sub_le i)]] at e
  rw [scale_eq, eq_div_iff he]
  linear_combination e

/-- The tail h u K 1 1 1 has the coefficients `edgeCoefficient d`. -/
theorem tail (S : EdgeSystem d u A K) (hd : 1 < d) (n : ℕ) :
    coeff n (X * (u * K 1 1 1)) = edgeCoefficient d n := by
  cases n with
  | zero => simp [edgeCoefficient]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_mul', edgeCoefficient_succ]
    exact Finset.sum_congr rfl fun i _ => by
      rw [(S.coefficients hd i).1, (S.coefficients hd (n-i)).2.1]

end EdgeSystem
end
end SparseLaw.Stationary
