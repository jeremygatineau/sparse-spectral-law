module

public import SparseLaw.MessageLaw.Regular

@[expose] public section


/-! # The common value and curvature weights -/

noncomputable section
namespace SparseLaw.MessageLaw

variable {d x y z t s : ℝ}

/-- The derivative in the message is at most one, uniformly in the mark. -/
lemma W_mark_lip (hd : 0 < d) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x / (1+t*x/d)^2 - y / (1+t*y/d)^2| ≤ |x-y| := by
  have hd₁ : 1 ≤ 1+t*x/d := le_add_of_nonneg_right (by positivity)
  have hd₂ : 1 ≤ 1+t*y/d := le_add_of_nonneg_right (by positivity)
  have hm : 1 ≤ (1+t*x/d)*(1+t*y/d) := one_le_mul_of_one_le_of_one_le hd₁ hd₂
  have e : x / (1+t*x/d)^2 - y / (1+t*y/d)^2 =
      (x-y)*(1-(t*x/d)*(t*y/d)) / ((1+t*x/d)*(1+t*y/d))^2 := by
    field_simp
    ring
  rw [e, abs_div, abs_of_nonneg (sq_nonneg ((1+t*x/d)*(1+t*y/d))), div_le_iff₀ (by positivity), abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine le_trans ?_ (le_self_pow₀ hm (by decide : 2 ≠ 0))
  rw [abs_le]
  constructor <;> nlinarith only [show 0 ≤ t*x/d by positivity, show 0 ≤ t*y/d by positivity,
    show 0 ≤ t*x/d*(t*y/d) by positivity]

lemma W_lip (hd : 0 < d) (P : FiniteLaw) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    |W d P t - W d P s| ≤ 2/d * P.E (fun x => x^2) * |t-s| := by
  unfold W
  rw [← P.sub, mul_comm _ |t-s|, ← mul_assoc, ← P.mul]
  refine P.abs_le fun x hx => ?_
  let l := 1+t*x/d
  let r := 1+s*x/d
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  have hr : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have pl := zero_lt_one.trans_le hl
  have pr := zero_lt_one.trans_le hr
  have e : x / l^2 - x / r^2 = (s-t) * (x^2/d) * (l+r) / (l*r)^2 := by
    field_simp
    unfold l r
    field_simp
    ring
  rw [e, abs_div, abs_of_nonneg (sq_nonneg (l*r)), div_le_iff₀ (by positivity), abs_mul, abs_mul,
    abs_of_pos (add_pos pl pr), abs_of_nonneg (show 0 ≤ x^2/d by positivity), abs_sub_comm s t]
  have v : l+r ≤ 2*(l*r)^2 := by
    have h := one_le_mul_of_one_le_of_one_le hl hr
    nlinarith only [le_self_pow₀ h (by decide : 2 ≠ 0), mul_le_mul_of_nonneg_left hr pl.le,
      mul_le_mul_of_nonneg_right hl pr.le]
  refine (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ |t-s| *(x^2/d))).trans_eq ?_
  ring

lemma W_tail (hd : 0 < d) (P : FiniteLaw) (ht : 0 < t) : W d P t ≤ d/t := by
  refine P.le fun x hx => ?_
  have h := show 0 ≤ t*x/d by positivity
  rw [div_le_div_iff₀ (by positivity) ht]
  have := (div_le_iff₀ hd).mp (show t*x/d ≤ (1+t*x/d)^2 by nlinarith)
  linarith

namespace Bounds
variable {D : Bounds} {P : FiniteLaw}

lemma Mark.lip (h : D.Mark P) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    |W D.d P t - W D.d P s| ≤ 2/D.d * D.M * |t-s| :=
  (W_lip D.dp P ht hs).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.second (div_nonneg (by norm_num) D.dp.le)) (abs_nonneg _))

lemma Mark.initial (h : D.Mark P) : D.c ≤ W D.d P 0 := by
  simp only [W,zero_mul,zero_div,add_zero,one_pow,div_one]
  exact h.lower

/-- A uniform lower bound on every fixed compact interval. -/
lemma W_compact (D : Bounds) {T : ℝ} (hT : 0 < T) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {P : FiniteLaw}, D.Mark P →
      ∀ t, 0 ≤ t → t ≤ T → γ ≤ W D.d P t := by
  have hc := D.hc
  have hm := D.Mp
  have hd := D.dp
  let R := 2*D.M/D.c
  let H := (1+T*R/D.d)^2
  have hR : 0 < R := by unfold R; positivity
  have hH : 0 < H := by unfold H; positivity
  refine ⟨D.c/2/H, by positivity, ?_⟩
  intro P hp t ht ht'
  have cmp (x : ℝ) (hx : 0 ≤ x) : id x ≤
      H * (x / (1+t*x/D.d)^2) + R⁻¹ * x^2 := by
    change x ≤ _
    rcases le_total x R with h | h
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm H]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul ht' h hx hT.le) hd.le) _) _) hx
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [← div_eq_inv_mul, le_div_iff₀ hR, sq]
      exact mul_le_mul_of_nonneg_left h hx
  have c := hp.lower.trans (P.mono cmp)
  rw [P.add, P.mul, P.mul] at c
  have z : R⁻¹ * P.E (fun x => x^2) ≤ D.c/2 :=
    (mul_le_mul_of_nonneg_left hp.second (inv_nonneg.mpr hR.le)).trans_eq (by unfold R; field_simp)
  rw [div_le_iff₀ hH]
  unfold W
  linarith only [c, z]

end Bounds
end SparseLaw.MessageLaw
