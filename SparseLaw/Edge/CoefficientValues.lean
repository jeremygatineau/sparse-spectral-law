module

public import SparseLaw.Edge.Coefficients

@[expose] public section


/-! The first three coefficients of the edge expansion as rational functions of d.

They come from evaluating the recursion of `Edge/Coefficients` for real d > 1. The corrections of first
order have a common form (`correction_one`): with M a = `moment d a 0` they are
j (M a M b - s₀ M (a+1) M (b+1)). The other values are computed one by one in the order of the
recursion (`values`). The first two coefficients are also in `Stationary.edge_quadratic`. -/

namespace SparseLaw.Stationary
noncomputable section
open EdgeRecursion
variable {d : ℝ}

/-- The corrections of first order are linear in the stage j. -/
private lemma correction_one (a b j : ℕ) : correction d a b j 1 =
    j * (moment d a 0 * moment d b 0 - scale d 0 * (moment d (a+1) 0 * moment d (b+1) 0)) := by
  induction j with
  | zero => simp [correction_zero_left]
  | succ j ih =>
    rw [correction_succ_succ d a b j 0, ih]
    simp only [zero_add, Finset.sum_range_one, kernel_eq, correction_zero_right, Nat.sub_zero]
    push_cast; ring

/-- Unfold one step of the recursion, insert the values that are known from the context, and compare
two rational functions of d. -/
local macro "evaluate" e:term : tactic => `(tactic| (
  refine Eq.trans $e ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, kernel_eq, moment_zero, moment_one,
    correction_zero_left, correction_zero_right, correction_one, Nat.choose_succ_succ,
    Nat.choose_zero_right, Nat.choose_zero_succ, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
    Nat.cast_add, pow_zero, pow_one, div_one, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add,
    sub_zero, Nat.reduceAdd, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, *]
  all_goals field_simp
  all_goals ring))

/-- The values that enter the first three coefficients. -/
private lemma values (hd : 1 < d) : (d ≠ 0 ∧ d - 1 ≠ 0 ∧ d + 1 ≠ 0 ∧ d^2 + d + 1 ≠ 0) ∧
    moment d 2 0 = d/(d - 1) ∧
    correction d 1 1 1 2 = (3*d^2 + 3*d + 1)/((d - 1)^2*(d + 1)^2) ∧
    scale d 0 = (d - 1)/d ∧ scale d 1 = (2*d + 3)/(d*(d + 1)) ∧
    scale d 2 = -(6*d^4 + 17*d^3 + 25*d^2 + 22*d + 11)/(d*(d - 1)*(d + 1)^2*(d^2 + d + 1)) := by
  have h0 : d ≠ 0 := by positivity
  have h1 : d - 1 ≠ 0 := sub_ne_zero.mpr hd.ne'
  have h2 : d + 1 ≠ 0 := by positivity
  have h3 : d^2 + d + 1 ≠ 0 := by positivity
  have a2 : 1 - 1/d^2 = (d-1)*(d+1)/d^2 := by field_simp; ring
  have a3 : 1 - 1/d^3 = (d-1)*(d^2+d+1)/d^3 := by field_simp; ring
  have m20 : moment d 2 0 = d/(d - 1) := by evaluate moment_succ_succ d 0 0
  have m30 : moment d 3 0 = d^2*(d + 2)/((d - 1)^2*(d + 1)) := by evaluate moment_succ_succ d 1 0
  have m40 : moment d 4 0 = d^3*(d^3 + 5*d^2 + 6*d + 6)/((d - 1)^3*(d + 1)*(d^2 + d + 1)) := by
    evaluate moment_succ_succ d 2 0
  have s0 : scale d 0 = (d - 1)/d := by evaluate scale_eq d 0
  have m21 : moment d 2 1 = -2*d/((d - 1)^2*(d + 1)) := by evaluate moment_succ_succ d 0 1
  have m31 : moment d 3 1 = -3*d^2*(2*d^3 + 4*d^2 + 5*d + 4)/((d - 1)^3*(d + 1)^2*(d^2 + d + 1)) := by
    evaluate moment_succ_succ d 1 1
  have s1 : scale d 1 = (2*d + 3)/(d*(d + 1)) := by evaluate scale_eq d 1
  have c011 : correction d 0 1 1 2 = 0 := by evaluate correction_succ_succ d 0 1 0 1
  have c021 : correction d 0 2 1 2 =
      d*(3*d^3 + 6*d^2 + 8*d + 7)/((d - 1)^2*(d + 1)^2*(d^2 + d + 1)) := by
    evaluate correction_succ_succ d 0 2 0 1
  have c111 : correction d 1 1 1 2 = (3*d^2 + 3*d + 1)/((d - 1)^2*(d + 1)^2) := by
    evaluate correction_succ_succ d 1 1 0 1
  have c121 : correction d 1 2 1 2 =
      d*(8*d^3 + 11*d^2 + 14*d + 3)/((d - 1)^3*(d + 1)*(d^2 + d + 1)) := by
    evaluate correction_succ_succ d 1 2 0 1
  have c022 : correction d 0 2 2 2 =
      d*(2*d^4 + 14*d^3 + 25*d^2 + 26*d + 17)/((d - 1)^2*(d + 1)^2*(d^2 + d + 1)) := by
    evaluate correction_succ_succ d 0 2 1 1
  have m22 : moment d 2 2 =
      d*(2*d^4 + 14*d^3 + 25*d^2 + 26*d + 17)/((d - 1)^3*(d + 1)^2*(d^2 + d + 1)) := by
    evaluate moment_succ_succ d 0 2
  refine ⟨⟨h0, h1, h2, h3⟩, m20, c111, s0, s1, ?_⟩
  evaluate scale_eq d 2

variable (hd : 1 < d)
include hd

/-- The slope of the tail at the edge. -/
theorem edgeCoefficient_one : edgeCoefficient d 1 = (d-1)/d := by
  obtain ⟨⟨h0, h1, h2, h3⟩, m20, c, s0, s1, s2⟩ := values hd
  evaluate edgeCoefficient_succ d 0

/-- The quadratic coefficient. -/
theorem edgeCoefficient_two : edgeCoefficient d 2 = (d+2)/(d*(d+1)) := by
  obtain ⟨⟨h0, h1, h2, h3⟩, m20, c, s0, s1, s2⟩ := values hd
  evaluate edgeCoefficient_succ d 1

/-- The cubic coefficient, which is negative. -/
theorem edgeCoefficient_three : edgeCoefficient d 3 =
    -(5*d^4 + 18*d^3 + 28*d^2 + 26*d + 13) / (d*(d-1)*(d+1)^2*(d^2+d+1)) := by
  obtain ⟨⟨h0, h1, h2, h3⟩, m20, c, s0, s1, s2⟩ := values hd
  evaluate edgeCoefficient_succ d 2

end
end SparseLaw.Stationary
