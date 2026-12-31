module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section


/-! The cubic c f³ + u f = 1 of the edge window, for any real drift u.

It has exactly one positive root f (`positive_root`), although the cubic is not increasing on ℝ₊ if
u < 0. The root is stable in the coefficient c (`stability`). At q = 1 + u ε², η = ε³ the ratio m/ε
solves the cubic with a coefficient close to c, and so it is close to f. -/
namespace SparseLaw.Window

/-- Two positive roots, for the coefficients c and C, differ by at most |c - C| f/C. -/
theorem stability {c C u f x : ℝ} (hC : 0 < C) (hf : 0 < f) (hx : 0 < x)
    (ef : c * f ^ 3 + u * f = 1) (ex : C * x ^ 3 + u * x = 1) :
    |x - f| ≤ |c - C| * f / C := by
  have ident : (x - f) * (1 + C * f * x * (x + f)) = (c - C) * f ^ 3 * x := by
    linear_combination f * ex - x * ef
  have ha := congrArg abs ident
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + C * f * x * (x + f)),
      abs_mul, abs_mul, abs_of_pos hx, abs_of_pos (pow_pos hf 3)] at ha
  rw [le_div_iff₀ hC]
  apply le_of_mul_le_mul_right _ (show 0 < f ^ 2 * x by positivity)
  nlinarith only [ha, show 0 ≤ |x - f| * (1 + C * f * x ^ 2) by positivity]

/-- The cubic has exactly one positive root. -/
theorem positive_root {c : ℝ} (hc : 0 < c) (u : ℝ) :
    ∃! f : ℝ, 0 < f ∧ c * f ^ 3 + u * f = 1 := by
  let R := 1 + (|u| + 1) / c
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hb : |u| + 1 ≤ c * R := by
    dsimp [R]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hc.ne']
    linarith
  have hr : 1 ≤ c * R ^ 3 + u * R := by
    have h : 1 ≤ c * R ^ 2 + u := by
      nlinarith [mul_le_mul_of_nonneg_left (show R ≤ R ^ 2 by nlinarith) hc.le, neg_le_abs u]
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ R by linarith)]
  have hcont : Continuous (fun x : ℝ => c * x ^ 3 + u * x) :=
    (continuous_const.mul (continuous_id.pow 3)).add (continuous_const.mul continuous_id)
  obtain ⟨f, hmem, ef⟩ := intermediate_value_Icc (show 0 ≤ R by linarith)
    hcont.continuousOn (show (1 : ℝ) ∈ Set.Icc _ _ from ⟨by simp, hr⟩)
  change c * f ^ 3 + u * f = 1 at ef
  have hf : 0 < f := lt_of_le_of_ne hmem.1 fun he => by rw [← he] at ef; simp at ef
  refine ⟨f, ⟨hf, ef⟩, ?_⟩
  rintro x ⟨hx, ex⟩
  have h := stability hc hf hx ef ex
  simpa [sub_eq_zero] using h

end SparseLaw.Window
