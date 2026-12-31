module

public import SparseLaw.Flow.Triangle

@[expose] public section


/-! # A quantitative diagonal bound for the triangle comparison -/

noncomputable section
namespace SparseLaw.Slope
open Flow Set

private def curvature (p : ℝ) := (1 - 2*p) / (p*(1-p))

private lemma triangle_form {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a + b + c = 1) (h k : ℝ) :
    2*b*c*h^2 ≤ h^2*curvature a + k^2*curvature b + (h+k)^2*curvature c := by
  have a1 : 0 < 1-a := by linarith
  have b1 : 0 < 1-b := by linarith
  have c1 : 0 < 1-c := by linarith
  have sum : curvature b + curvature c =
      a*(b*(1-c) + c*(1-b))/(b*c*(1-b)*(1-c)) := by
    unfold curvature
    field_simp
    rw [show a = 1-b-c by linarith]
    ring
  have pos : 0 < curvature b + curvature c := by rw [sum]; positivity
  have det : curvature a * (curvature b + curvature c) + curvature b * curvature c =
      2/((1-a)*(1-b)*(1-c)) := by
    rw [sum]
    unfold curvature
    field_simp
    rw [show a = 1-b-c by linarith]
    ring
  have bound : (curvature b + curvature c)*(2*b*c) ≤
      curvature a * (curvature b + curvature c) + curvature b * curvature c := by
    rw [det]
    have upper {p : ℝ} (hp : 0 < p) (hp' : 0 < 1-p) : curvature p ≤ 1/p := by
      unfold curvature
      field_simp
      linarith
    calc
      _ ≤ (1/b + 1/c)*(2*b*c) :=
        mul_le_mul_of_nonneg_right (add_le_add (upper hb b1) (upper hc c1)) (by positivity)
      _ = 2*(b+c) := by field_simp; ring
      _ ≤ 2 := by linarith
      _ ≤ _ := by
        rw [le_div_iff₀ (by positivity)]
        have hbc : (1-a)*(1-b) ≤ 1 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hbc c1.le]
  apply le_of_mul_le_mul_left _ pos
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right bound (sq_nonneg h)).trans ?_
  linear_combination sq_nonneg ((curvature b + curvature c)*k + curvature c*h)

private lemma slope_segment {r k s : ℝ} (h0 : 0 < r + s*k) (h1 : r + s*k < 1) :
    HasDerivAt (fun t => Slightly.slope (r + t*k)) (curvature (r + s*k)*k) s := by
  have e : 0 < 1 - (r + s*k) := sub_pos.mpr h1
  have l : HasDerivAt (fun t => r + t*k) k s := by
    have d := ((hasDerivAt_id' s).mul_const k).const_add r
    rwa [one_mul] at d
  refine ((l.mul (l.const_sub 1)).log (mul_pos h0 e).ne').congr_deriv ?_
  simp only [curvature, Pi.mul_apply]
  field_simp
  ring

/-- The off-diagonal masses of the first triple alone control the diagonal difference. -/
theorem triple_coercive {x y : Tri} (hx : Inside x) (hy : Inside y) :
    (2/3:ℝ) * x.2 * Flow.rest x * (x.1 - y.1)^2 ≤ triCost x y := by
  let h := x.1 - y.1
  let k := x.2 - y.2
  let j := rest x - rest y
  let D := (2/3:ℝ) * x.2 * rest x * h^2
  let F := fun s : ℝ => h * Slightly.slope (y.1 + s*h) +
    k * Slightly.slope (y.2 + s*k) + j * Slightly.slope (rest y + s*j) - D*s^3
  have step {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
      ∃ d, HasDerivAt F d s ∧ 0 ≤ d := by
    have coord {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
        0 < b + s*(a-b) ∧ s*a ≤ b + s*(a-b) := by
      have low : s*a ≤ b + s*(a-b) := by nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) hb.le]
      refine ⟨?_, low⟩
      rcases hs.1.eq_or_lt with e | e
      · simpa [← e] using hb
      exact (mul_pos e ha).trans_le low
    have a : 0 < y.1 + s*h := (coord hx.1 hy.1).1
    have b : 0 < y.2 + s*k := (coord hx.2.1 hy.2.1).1
    have c : 0 < rest y + s*j := (coord hx.2.2 hy.2.2).1
    have sum : y.1 + s*h + (y.2 + s*k) + (rest y + s*j) = 1 := by
      unfold h k j rest
      ring
    have da := (slope_segment a (by linarith)).const_mul h
    have db := (slope_segment b (by linarith)).const_mul k
    have dc := (slope_segment c (by linarith)).const_mul j
    refine ⟨_, (((da.add db).add dc).sub ((hasDerivAt_pow 3 s).const_mul D)), ?_⟩
    have low := mul_le_mul (coord hx.2.1 hy.2.1).2 (coord hx.2.2 hy.2.2).2
      (mul_nonneg hs.1 hx.2.2.le) b.le
    have form := triangle_form a b c sum h k
    have ej : j = -(h+k) := by unfold j h k rest; ring
    rw [← neg_eq_iff_eq_neg.mpr ej] at form
    norm_num [D]
    linear_combination form + 2*h^2*low
  have mono : MonotoneOn F (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s hs => (step hs).choose_spec.1.continuousAt.continuousWithinAt)
      (fun s hs => (step (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt)
      fun s hs => ?_
    obtain ⟨d, hd, hd0⟩ := step (interior_subset hs)
    rwa [hd.deriv]
  have endpoints := mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [F, D, h, k, j, zero_mul, one_mul, add_zero, add_sub_cancel, one_pow,
    zero_pow (by decide : 3 ≠ 0), mul_zero, sub_zero, mul_one] at endpoints
  unfold triCost gradCost
  linarith only [endpoints]

end SparseLaw.Slope
