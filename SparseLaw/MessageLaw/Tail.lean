module

public import SparseLaw.MessageLaw.Regular

@[expose] public section


/-! # A common linear envelope for the two response kernels -/

noncomputable section
namespace SparseLaw.MessageLaw.Bounds
open Loss (ind)

variable {d q s u t : ℝ}

lemma a_mul_le_A (hd : 0 < d) (hq : 0 < q) (hs : 0 ≤ s) (hu : 0 ≤ u) (ht : 0 ≤ t) :
    a d q s u t * t ≤ A d q s u t := by
  have h : 0 < q + u*(s+t/d) := by positivity
  calc
    _ ≤ 1/(d*(q + u*(s+t/d))) * t := by
      apply mul_le_mul_of_nonneg_right _ ht
      unfold a
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_nonneg (show 0 ≤ u*(s+t/d) by positivity)
        (show 0 ≤ d*(q+u*(s+t/d)) by positivity)]
    _ = (t/d)/(q + u*(s+t/d)) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_left hs) h.le

lemma b_mul_le_B (hd : 0 < d) (hq : 0 < q) (hs : 0 ≤ s) (hu : 0 ≤ u) (ht : 0 ≤ t) :
    b d q s u t * t ≤ B d q s u t := by
  have h : B d q s u t * (t/d) ≤ 1 := by
    unfold B out
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [hq, mul_nonneg hs hu]
  unfold b
  convert mul_le_mul_of_nonneg_left h (B_nonneg hd hq hs hu ht) using 1 <;> ring

variable (D : Bounds)

private lemma own (hl : D.l ≤ q) (hs : 0 ≤ s) (hu : 0 ≤ u) (ht : 0 ≤ t) :
    a D.d q s u t * linear (A D.d q s u t) ≤
      1 + 1/D.c + (1/D.l)*s + (1/(D.d*D.l)^2*t)*ind (u ≤ D.c) := by
  have hd := D.dp
  have hp := D.lp
  have hc := D.hc
  have hq := hp.trans_le hl
  have ha := (a_le hd hq hs hu ht).trans
    (div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < D.d*D.l)
      (mul_le_mul_of_nonneg_left hl hd.le))
  have h1 := ha.trans (div_le_self zero_le_one D.gain.le)
  unfold linear
  by_cases h : u ≤ D.c
  · rw [Loss.ind_true h, mul_one]
    have hA := (out_le hq (show 0 ≤ s+t/D.d by positivity) hu).trans
      (div_le_div_of_nonneg_left (by positivity) hp hl)
    calc
      _ ≤ 1 + (1/D.l)*s + 1/(D.d*D.l)^2*t := by
        have hA' : A D.d q s u t ≤ (1/D.l)*s + 1/(D.d*D.l)*t :=
          hA.trans_eq (by ring)
        refine (mul_le_mul_of_nonneg_left (add_le_add_right hA' 1)
          (a_nonneg hd hq s u t)).trans ?_
        rw [← add_assoc, mul_add]
        apply add_le_add
        · exact mul_le_of_le_one_left (by positivity) h1
        · exact (mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq (by ring)
      _ ≤ _ := by linarith [one_div_pos.mpr hc]
  · rw [Loss.ind_false h, mul_zero]
    have hA : A D.d q s u t ≤ 1/D.c := by
      unfold A out
      rw [div_le_div_iff₀ (by positivity) hc]
      nlinarith only [hq, mul_le_mul_of_nonneg_right (le_of_not_ge h)
        (show 0 ≤ s+t/D.d by positivity)]
    exact (mul_le_of_le_one_left (by unfold A out; positivity) h1).trans
      (by linarith [mul_nonneg (one_div_pos.mpr hp).le hs])

private lemma other (hl : D.l ≤ q) (hs : 0 ≤ s) (hu : 0 ≤ u) (ht : 0 ≤ t) :
    b D.d q s u t * (linear (B D.d q s u t) + b D.d q s u t) ≤
      2/D.l^2*u^2 + 2/D.l^4*u^4 := by
  have hd := D.dp
  have hp := D.lp
  have hq := hp.trans_le hl
  have hB := B_nonneg hd hq hs hu ht
  have hb : b D.d q s u t ≤ (u/D.l)^2 :=
    (div_le_self (sq_nonneg _) D.hd.le).trans (pow_le_pow_left₀ hB
      ((B_le hd hq hs hu ht).trans (div_le_div_of_nonneg_left hu hp hl)) 2)
  have h := (B_le hd hq hs hu ht).trans (div_le_div_of_nonneg_left hu hp hl)
  calc
    _ ≤ (u/D.l)^2 * (2 + 2*(u/D.l)^2) := by
      apply mul_le_mul hb _ (add_nonneg (add_nonneg zero_le_one hB)
        (b_nonneg hd _ _ _ _)) (sq_nonneg _)
      nlinarith only [hb, h, sq_nonneg (u/D.l - 1), sq_nonneg (u/D.l)]
    _ = _ := by ring

private def envelope (t s u : ℝ) :=
  1 + 1/D.c + (1/D.l)*s + (1/(D.d*D.l)^2*t)*ind (u ≤ D.c) +
    (2/D.l^2*u^2 + 2/D.l^4*u^4)

private lemma common (hl : D.l ≤ q) (hs : 0 ≤ s) (hu : 0 ≤ u) (ht : 0 ≤ t) :
    a D.d q s u t * linear (A D.d q s u t) +
      b D.d q s u t * linear (B D.d q s u t) ≤ D.envelope t s u ∧
    linear t * (a D.d q s u t ^ 2 * 1 + b D.d q s u t ^ 2 * 1) ≤ D.envelope t s u := by
  have hd := D.dp
  have hq := D.lp.trans_le hl
  have ha := a_nonneg hd hq s u t
  have hb := b_nonneg hd q s u t
  have h1 := (a_le hd hq hs hu ht).trans (div_le_self zero_le_one
    (D.gain.le.trans (mul_le_mul_of_nonneg_left hl hd.le)))
  have h := add_le_add (D.own hl hs hu ht) (D.other hl hs hu ht)
  constructor
  · exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hb) hb)) h
  · refine le_trans ?_ h
    rw [mul_add]
    unfold linear
    apply add_le_add
    · nlinarith only [mul_le_mul_of_nonneg_left
        (add_le_add h1 (a_mul_le_A hd hq hs hu ht)) ha]
    · nlinarith only [mul_le_mul_of_nonneg_left (b_mul_le_B hd hq hs hu ht) hb, hb]

private def intercept :=
  D.d * (1 + 1/D.c + (1/D.l)*D.M + (2/D.l^2*D.M + 2/D.l^4*D.M))

private lemma average {P S U : FiniteLaw} (r : D.Row q P S U) (ht : 0 ≤ t) :
    D.d * S.E (fun s => U.E (D.envelope t s)) ≤
      D.intercept + D.e/(D.d*D.l^2)*t := by
  have hd := D.dp
  have hp := D.lp
  let m := 1/(D.d*D.l)^2*t
  calc
    _ ≤ D.d * S.E (fun s => 1 + 1/D.c + (1/D.l)*s + m*D.e +
          (2/D.l^2*D.M + 2/D.l^4*D.M)) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      apply S.mono
      intro s _
      unfold envelope
      rw [U.add, U.add, U.const, U.mul, U.add, U.mul, U.mul]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left r.right.small
        (by positivity))) (add_le_add (mul_le_mul_of_nonneg_left r.right.second
          (by positivity)) (mul_le_mul_of_nonneg_left r.right.fourth (by positivity)))
    _ ≤ D.d * (1 + 1/D.c + (1/D.l)*D.M + m*D.e +
          (2/D.l^2*D.M + 2/D.l^4*D.M)) := by
      rw [S.add, S.const, S.add, S.const, S.add, S.const, S.mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left r.left.mean (by positivity))) le_rfl) le_rfl) hd.le
    _ = _ := by unfold intercept m; field_simp; ring

private lemma affine {P S U : FiniteLaw} (r : D.Row q P S U) (ht : 0 ≤ t) :
    K D.d q S U linear linear t ≤ D.intercept + D.e/(D.d*D.l^2)*t ∧
    linear t * K₂ D.d q S U (fun _ => 1) t ≤ D.intercept + D.e/(D.d*D.l^2)*t := by
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_left (S.mono fun _ hs =>
      U.mono fun _ hu => (D.common r.low hs hu ht).1) D.dp.le) (D.average r ht)
  · unfold K₂
    rw [mul_left_comm, ← S.mul]
    refine le_trans (mul_le_mul_of_nonneg_left (S.mono ?_) D.dp.le) (D.average r ht)
    intro s hs
    rw [← U.mul]
    exact U.mono fun _ hu => (D.common r.low hs hu ht).2

/-- Uniform growth bounds and simultaneous strict contraction at infinity. -/
theorem tail (D : Bounds) : ∃ T θ C : ℝ, 1 ≤ T ∧ 0 < θ ∧ θ < 1 ∧ 0 < C ∧
    ∀ {q : ℝ} {P S U : FiniteLaw}, D.Row q P S U → ∀ t : ℝ, 0 ≤ t →
      K D.d q S U linear linear t ≤ linear t + C ∧
      K₂ D.d q S U (fun _ => 1) t ≤ C ∧
      (T ≤ t → K D.d q S U linear linear t ≤ θ * linear t ∧
        K₂ D.d q S U (fun _ => 1) t ≤ θ) := by
  let ρ := D.e/(D.d*D.l^2)
  have hp := mul_pos D.dp (pow_pos D.lp 2)
  have hρ : ρ < 1 := (div_lt_one hp).mpr D.loss
  obtain ⟨θ, hθ, hθ'⟩ := exists_between hρ
  have hpos := lt_of_le_of_lt (div_nonneg D.he hp.le) hθ
  let C := max 1 D.intercept
  have hC : 1 ≤ C := le_max_left _ _
  have hI : D.intercept ≤ C := le_max_right _ _
  refine ⟨max 1 (C/(θ-ρ)), θ, C, le_max_left _ _, hpos, hθ',
    zero_lt_one.trans_le hC, ?_⟩
  intro q P S U r t ht
  obtain ⟨h, h₂⟩ := D.affine r ht
  have hlin : 0 < linear t := by unfold linear; positivity
  have hsmall : D.intercept + ρ*t ≤ C + t :=
    add_le_add hI (mul_le_of_le_one_left ht hρ.le)
  refine ⟨h.trans (hsmall.trans ?_), (mul_le_mul_iff_right₀ hlin).mp
    (h₂.trans (hsmall.trans ?_)), ?_⟩
  · unfold linear
    linarith
  · unfold linear
    nlinarith only [mul_le_mul_of_nonneg_left hC ht]
  · intro hT
    have hlarge : D.intercept + ρ*t ≤ θ * linear t := by
      have he := (div_le_iff₀ (sub_pos.mpr hθ)).mp (le_of_max_le_right hT)
      unfold linear
      linarith only [he, hI, hpos]
    exact ⟨h.trans hlarge, (mul_le_mul_iff_right₀ hlin).mp
      (h₂.trans (hlarge.trans_eq (mul_comm _ _)))⟩

end SparseLaw.MessageLaw.Bounds
