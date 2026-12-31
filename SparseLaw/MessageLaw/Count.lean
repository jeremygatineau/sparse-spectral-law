module

public import SparseLaw.Tree.PoissonMoments
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! Binomial to Poisson comparison for polynomially bounded functions of the count. -/

open scoped NNReal
open Real

noncomputable section
namespace SparseLaw.MessageLaw

/-- Mass at k of the binomial count with n trials of probability d/n. -/
def binWeight (d : ℝ≥0) (n k : ℕ) : ℝ :=
  n.choose k * ((d : ℝ) / n)^k * (1 - (d : ℝ) / n)^(n-k)

private def falling (n k : ℕ) : ℝ := (n.descFactorial k : ℝ) / (n : ℝ)^k

private lemma falling_le (n k : ℕ) : falling n k ≤ 1 := by
  unfold falling
  exact div_le_one_of_le₀ (by exact_mod_cast Nat.descFactorial_le_pow n k) (by positivity)

private lemma falling_lower {n : ℕ} (hn : 0 < (n : ℝ)) (k : ℕ) :
    1 - (k : ℝ)^2 / n ≤ falling n k := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    have ht : (n : ℝ) - k ≤ ↑(n - k) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show n ≤ n - k + k by omega)
    have hf : 0 ≤ falling n k := by unfold falling; positivity
    calc
      _ ≤ falling n k - k / (n : ℝ) := by
        push_cast
        refine le_trans ?_ (sub_le_sub ih (le_refl ((k : ℝ) / n)))
        field_simp
        nlinarith
      _ ≤ (1 - k / (n : ℝ)) * falling n k := by
        nlinarith [mul_le_mul_of_nonneg_left (falling_le n k)
          (show 0 ≤ (k : ℝ) / n by positivity)]
      _ ≤ (↑(n-k) / (n : ℝ)) * falling n k := by
        apply mul_le_mul_of_nonneg_right _ hf
        rw [← div_self hn.ne', ← sub_div]
        exact div_le_div_of_nonneg_right ht hn.le
      _ = falling n (k+1) := by
        simp only [falling, Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
        ring

private lemma bin_factor (d : ℝ≥0) (n k : ℕ) :
    binWeight d n k = falling n k * (exp d * (1 - (d : ℝ) / n)^(n-k)) *
      poissonWeight d k := by
  rw [binWeight, falling, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    poissonWeight, exp_neg, div_pow]
  have h : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private lemma trial_lower {d n : ℝ} (hn : 0 < n) (h : 2*d ≤ n) :
    1 - (d/n)^2 ≤ exp (d/n) * (1 - d/n) := by
  have hp : d/n ≤ 1 := (div_le_iff₀ hn).mpr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp (d/n)) (sub_nonneg.mpr hp)]

private lemma survival_lower {d : ℝ} {n : ℕ} (hd : 0 ≤ d) (hn : 0 < (n : ℝ))
    (h : 2*d ≤ n) (k : ℕ) :
    1 - d^2 / n ≤ exp d * (1 - d/n)^(n-k) := by
  have hp : d/n ≤ 1 := (div_le_iff₀ hn).mpr (by linarith)
  have hp' : 0 ≤ d/n := by positivity
  calc
    _ = 1 + n * (-(d/n)^2) := by field_simp; ring
    _ ≤ (1 + (-(d/n)^2))^n := one_add_mul_le_pow (by nlinarith) n
    _ ≤ (exp (d/n) * (1 - d/n))^n := by
      apply pow_le_pow_left₀ (by nlinarith)
      simpa only [sub_eq_add_neg] using trial_lower hn h
    _ = exp d * (1 - d/n)^n := by
      rw [mul_pow, ← exp_nat_mul, mul_div_cancel₀ _ hn.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le n k)) (exp_pos _).le

private lemma survival_upper {d : ℝ} {n : ℕ} (hd : 0 ≤ d) (hn : 0 < (n : ℝ))
    (h : 2*d ≤ n) (k : ℕ) :
    exp d * (1 - d/n)^(n-k) ≤ 1 + exp d * d * k / n := by
  have hp : d/n ≤ 1 := (div_le_iff₀ hn).mpr (by linarith)
  let x := d + ↑(n-k) * (-(d/n))
  have hx : x ≤ d := by
    unfold x
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by exact neg_nonpos.mpr (by positivity)))
  have hk : x ≤ d * k / n := by
    have ht : (n : ℝ) ≤ ↑(n-k) + (k : ℝ) := by
      exact_mod_cast (show n ≤ n-k+k by omega)
    unfold x
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left ht hd]
  calc
    _ ≤ exp d * exp (-(d/n))^(n-k) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-(d/n))]) _
    _ = exp x := by rw [← exp_nat_mul, ← exp_add]
    _ ≤ 1 + exp x * x := by
      have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
      rw [← exp_add, add_neg_cancel, exp_zero] at he
      linarith
    _ ≤ 1 + exp d * (d * k / n) := by
      exact add_le_add_right ((mul_le_mul_of_nonneg_left hk (exp_pos x).le).trans
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx) (by positivity))) _
    _ = _ := by ring

/-- Relative mass error, including counts beyond the support of the binomial law. -/
theorem binWeight_error {d : ℝ≥0} (hd : 1 < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 * (d : ℝ) ≤ n → ∀ k : ℕ,
      |binWeight d n k - poissonWeight d k| ≤
        C * (1 + (k : ℝ)^2) / n * poissonWeight d k := by
  refine ⟨1 + (d : ℝ)^2 + exp d * d, by positivity, fun n h k => ?_⟩
  have hn : 0 < (n : ℝ) := by linarith
  have hp : (d : ℝ)/n ≤ 1 := (div_le_iff₀ hn).mpr (by linarith)
  have hf : 0 ≤ falling n k := by unfold falling; positivity
  have he : 0 ≤ exp d * (d : ℝ) := by positivity
  rw [bin_factor, ← sub_one_mul, abs_mul, abs_of_nonneg poissonWeight_nonneg]
  apply mul_le_mul_of_nonneg_right _ poissonWeight_nonneg
  rw [abs_le]
  constructor
  · have hl := mul_le_mul_of_nonneg_left (survival_lower d.coe_nonneg hn h k) hf
    have ht := mul_le_mul_of_nonneg_right (falling_le n k)
      (show 0 ≤ (d : ℝ)^2 / n by positivity)
    have hc : ((d : ℝ)^2 + (k : ℝ)^2) / n ≤
        (1 + (d : ℝ)^2 + exp d * d) * (1 + (k : ℝ)^2) / n := by
      gcongr
      nlinarith [mul_nonneg he (sq_nonneg (k : ℝ)), sq_nonneg ((d : ℝ)*k)]
    rw [add_div] at hc
    linarith [falling_lower hn k]
  · have hu := mul_le_of_le_one_left
      (show 0 ≤ exp d * (1 - (d : ℝ)/n)^(n-k) from
        mul_nonneg (exp_pos _).le (pow_nonneg (sub_nonneg.mpr hp) _)) (falling_le n k)
    refine le_trans (sub_le_iff_le_add'.mpr (hu.trans (survival_upper d.coe_nonneg hn h k))) ?_
    apply div_le_div_of_nonneg_right _ hn.le
    exact mul_le_mul (by nlinarith) (by nlinarith [sq_nonneg ((k : ℝ)-1)])
      (by positivity) (by positivity)

/-- Exponential tilting controls polynomial growth of any fixed degree. -/
lemma summable_poisson_poly (d : ℝ≥0) (j : ℕ) :
    Summable fun k : ℕ => poissonWeight d k * (1 + (k : ℝ))^j := by
  have hs := (Real.summable_pow_div_factorial ((d : ℝ) * exp j)).mul_left (exp (-(d : ℝ)))
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg poissonWeight_nonneg
    (by positivity)) (fun k => ?_) hs
  calc
    _ ≤ poissonWeight d k * (exp k)^j := by
      apply mul_le_mul_of_nonneg_left _ poissonWeight_nonneg
      exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp k]) _
    _ = _ := by
      rw [poissonWeight, mul_pow, ← exp_nat_mul, ← exp_nat_mul, mul_comm (j : ℝ)]
      ring

/-- Uniform approximation for all tests of a prescribed polynomial growth. -/
theorem bin_error {d : ℝ≥0} (hd : 1 < (d : ℝ)) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 * (d : ℝ) ≤ n → ∀ f : ℕ → ℝ,
      (∀ k : ℕ, |f k| ≤ (1 + (k : ℝ))^j) →
      |(∑ k ∈ Finset.range (n+1), binWeight d n k * f k) -
        ∑' k, poissonWeight d k * f k| ≤ C/n := by
  obtain ⟨A, hA, ha⟩ := binWeight_error hd
  let g := fun k : ℕ => poissonWeight d k * (1 + (k : ℝ))^(2+j)
  have hg : Summable g := summable_poisson_poly d (2+j)
  have hg₀ : 0 ≤ ∑' k, g k :=
    tsum_nonneg fun k => mul_nonneg poissonWeight_nonneg (by positivity)
  refine ⟨A * (∑' k, g k) + 1, by positivity, fun n hn f hf => ?_⟩
  have hb : HasSum (fun k => binWeight d n k * f k)
      (∑ k ∈ Finset.range (n+1), binWeight d n k * f k) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    simp [binWeight, Nat.choose_eq_zero_of_lt (show n < k by omega)]
  have hp : Summable fun k => poissonWeight d k * f k := by
    refine Summable.of_norm_bounded (summable_poisson_poly d j) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg poissonWeight_nonneg]
    exact mul_le_mul_of_nonneg_left (hf k) poissonWeight_nonneg
  have hs := hb.summable.sub hp
  rw [← hb.tsum_eq, ← hb.summable.tsum_sub hp, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  refine (hs.norm.tsum_le_tsum (fun k => ?_) (hg.mul_left (A/n))).trans ?_
  · simp only [Real.norm_eq_abs, ← sub_mul, abs_mul]
    calc
      _ ≤ A * (1 + (k : ℝ)^2) / n * poissonWeight d k * (1 + (k : ℝ))^j :=
        mul_le_mul (ha n hn k) (hf k) (abs_nonneg _)
          (mul_nonneg (by positivity) poissonWeight_nonneg)
      _ ≤ A * (1 + (k : ℝ))^2 / n * poissonWeight d k * (1 + (k : ℝ))^j := by
        have hw : 0 ≤ poissonWeight d k := poissonWeight_nonneg
        gcongr
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      _ = _ := by unfold g; rw [pow_add]; ring
  · rw [tsum_mul_left, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end SparseLaw.MessageLaw
