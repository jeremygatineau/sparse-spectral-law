module

public import SparseLaw.MessageLaw.Jet

@[expose] public section


/-! # Smooth discrepancies and a contraction for two signed marginals -/

noncomputable section
namespace SparseLaw.MessageLaw
open FiniteLaw

def action (P Q : FiniteLaw) (J : Jet) : ℝ := P.E J.val - Q.E J.val

def disc (P Q : FiniteLaw) : ℝ :=
  sSup {a : ℝ | ∃ J : Jet, J.Bound 1 ∧ a = |action P Q J|}

def Weighted (P Q : FiniteLaw) (u w : ℝ → ℝ) : ℝ :=
  sSup {a : ℝ | ∃ J : Jet, J.Controls u w ∧ a = |action P Q J|}

/-- Common lower and upper comparison constants on the support of the laws. -/
structure Envelopes (u w : ℝ → ℝ) (a b : ℝ) : Prop where
  pos : 0 < a
  lower : ∀ x, 0 ≤ x → a * (1+x) ≤ u x ∧ a ≤ w x
  upper : ∀ x, 0 ≤ x → u x ≤ b * (1+x) ∧ w x ≤ b

variable {P Q : FiniteLaw} {J : Jet} {u w : ℝ → ℝ} {a b C : ℝ}

lemma action_scale (P Q : FiniteLaw) (J : Jet) (c : ℝ) :
    action P Q (J.scale c) = c * action P Q J := by
  simp only [action, Jet.scale, FiniteLaw.mul, mul_sub]

private lemma action_bound (P Q : FiniteLaw) (h : J.Bound C) (hc : 0 ≤ C) :
    |action P Q J| ≤ P.E (fun x => C*(1+x)*x) + Q.E (fun x => C*(1+x)*x) := by
  have hv : ∀ x, 0 ≤ x → |J.val x - J.val 0| ≤ C*(1+x)*x := by
    intro x hx
    have H := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := x)
      (f := J.val) (f' := J.slope) (C := C*(1+x))
      (fun y hy => (J.first y hy.1).hasDerivWithinAt)
      (fun y hy => by
        rw [Real.norm_eq_abs]
        exact (h y hy.1).1.trans (mul_le_mul_of_nonneg_left
          (add_le_add_right hy.2.le _) hc)) x ⟨hx, le_rfl⟩
    simpa using H
  have H := (abs_sub _ _).trans (add_le_add
    (P.abs_le (f := fun x => J.val x - J.val 0) hv)
    (Q.abs_le (f := fun x => J.val x - J.val 0) hv))
  rwa [P.sub, Q.sub, P.const, Q.const, sub_sub_sub_cancel_right] at H

namespace Envelopes

variable (e : Envelopes u w a b)
include e

lemma bpos : 0 < b := e.pos.trans_le ((e.lower 0 le_rfl).2.trans (e.upper 0 le_rfl).2)

lemma zero : (Jet.const 0).Controls u w := by
  intro x hx
  have ha := e.pos
  simpa [Jet.const] using And.intro
    ((show 0 ≤ a*(1+x) by positivity).trans (e.lower x hx).1)
    (ha.le.trans (e.lower x hx).2)

lemma test_le (P Q : FiniteLaw) (h : J.Controls u w) :
    |action P Q J| ≤ Weighted P Q u w := by
  refine le_csSup ?_ ⟨J, h, rfl⟩
  refine ⟨P.E (fun x => b*(1+x)*x) + Q.E (fun x => b*(1+x)*x), ?_⟩
  rintro _ ⟨K, hk, rfl⟩
  exact action_bound P Q (K.controls_plain hk (fun x hx => (e.upper x hx).1)
    (fun x hx => (e.upper x hx).2)) e.bpos.le

lemma weighted_le (h : ∀ J : Jet, J.Controls u w → |action P Q J| ≤ C) :
    Weighted P Q u w ≤ C := by
  refine csSup_le ⟨_, Jet.const 0, e.zero, rfl⟩ ?_
  rintro _ ⟨K, hk, rfl⟩
  exact h K hk

lemma weighted_nonneg (P Q : FiniteLaw) : 0 ≤ Weighted P Q u w :=
  (abs_nonneg _).trans (e.test_le P Q e.zero)

lemma weighted_comm (P Q : FiniteLaw) : Weighted P Q u w = Weighted Q P u w := by
  have H : ∀ A B, Weighted A B u w ≤ Weighted B A u w := by
    intro A B
    apply e.weighted_le
    intro K hk
    exact (abs_sub_comm _ _).trans_le (e.test_le B A hk)
  exact le_antisymm (H P Q) (H Q P)

lemma weighted_triangle (P Q R : FiniteLaw) :
    Weighted P R u w ≤ Weighted P Q u w + Weighted Q R u w := by
  apply e.weighted_le
  intro K hk
  exact (abs_sub_le _ _ _).trans (add_le_add (e.test_le P Q hk) (e.test_le Q R hk))

lemma weighted_action_le (hc : 0 < C)
    (h : J.Controls (fun x => C*u x) (fun x => C*w x)) :
    |action P Q J| ≤ C * Weighted P Q u w := by
  have ht : (J.scale C⁻¹).Controls u w := by
    intro x hx
    simp only [Jet.scale, abs_mul, abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc]
    exact h x hx
  have H := e.test_le P Q ht
  rwa [action_scale, abs_mul, abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc] at H

end Envelopes

private lemma unitEnvelopes : Envelopes (fun x => 1*(1+x)) (fun _ => 1) 1 1 :=
  ⟨zero_lt_one, fun _ _ => ⟨le_rfl, le_rfl⟩, fun _ _ => ⟨le_rfl, le_rfl⟩⟩

lemma disc_nonneg (P Q : FiniteLaw) : 0 ≤ disc P Q :=
  unitEnvelopes.weighted_nonneg P Q

lemma disc_comm (P Q : FiniteLaw) : disc P Q = disc Q P :=
  unitEnvelopes.weighted_comm P Q

lemma disc_triangle (P Q R : FiniteLaw) : disc P R ≤ disc P Q + disc Q R :=
  unitEnvelopes.weighted_triangle P Q R

lemma action_le (hc : 0 < C) (h : J.Bound C) : |action P Q J| ≤ C * disc P Q := by
  apply unitEnvelopes.weighted_action_le hc
  simpa only [Jet.Bound, one_mul, mul_one] using h

lemma disc_le (h : ∀ J : Jet, J.Bound 1 → |action P Q J| ≤ C) : disc P Q ≤ C :=
  unitEnvelopes.weighted_le h

lemma mean_le_disc (P Q : FiniteLaw) : |P.E id - Q.E id| ≤ disc P Q :=
  unitEnvelopes.test_le P Q Jet.plain_bound

namespace Envelopes

variable (e : Envelopes u w a b)
include e

lemma weighted_le_disc (P Q : FiniteLaw) : Weighted P Q u w ≤ b * disc P Q := by
  apply e.weighted_le
  intro K hk
  exact action_le e.bpos (K.controls_plain hk (fun x hx => (e.upper x hx).1)
    (fun x hx => (e.upper x hx).2))

lemma disc_le_weighted (P Q : FiniteLaw) : disc P Q ≤ Weighted P Q u w / a := by
  apply disc_le
  intro K hk
  have ht : (K.scale a).Controls u w := by
    intro x hx
    have h := hk x hx
    simp only [one_mul] at h
    simp only [Jet.scale, abs_mul, abs_of_pos e.pos]
    exact ⟨(mul_le_mul_of_nonneg_left h.1 e.pos.le).trans (e.lower x hx).1,
      (mul_le_of_le_one_right e.pos.le h.2).trans (e.lower x hx).2⟩
  rw [le_div_iff₀ e.pos, mul_comm]
  simpa only [action_scale, abs_mul, abs_of_pos e.pos] using e.test_le P Q ht

lemma mean_le_weighted (P Q : FiniteLaw) :
    |P.E id - Q.E id| ≤ Weighted P Q u w / a :=
  (mean_le_disc P Q).trans (e.disc_le_weighted P Q)

omit e in
private lemma orient (P Q : FiniteLaw) (h : J.Controls u w) :
    ∃ K : Jet, K.Controls u w ∧ action P Q K = |action P Q J| := by
  by_cases hs : 0 ≤ action P Q J
  · exact ⟨J, h, (abs_of_nonneg hs).symm⟩
  refine ⟨J.scale (-1), ?_, ?_⟩
  · simpa [Jet.Controls, Jet.scale] using h
  · rw [action_scale, neg_one_mul, abs_of_neg (lt_of_not_ge hs)]

/-- Reverse the second sign and take the two suprema independently.
No extremizing tests are needed. -/
lemma pair_le {P₁ Q₁ P₂ Q₂ : FiniteLaw}
    (h : ∀ F G : Jet, F.Controls u w → G.Controls u w →
      action P₁ Q₁ F - action P₂ Q₂ G ≤ C) :
    Weighted P₁ Q₁ u w + Weighted P₂ Q₂ u w ≤ C := by
  apply le_sub_iff_add_le.mp
  apply e.weighted_le
  intro F hf
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  apply e.weighted_le
  intro G hg
  obtain ⟨A, ha, hA⟩ := orient P₁ Q₁ hf
  obtain ⟨B, hb, hB⟩ := orient Q₂ P₂ hg
  have H := h A B ha hb
  unfold action at hA hB H ⊢
  rw [abs_sub_comm (Q₂.E G.val) (P₂.E G.val)] at hB
  linarith

/-- A test-dependent contraction up to a uniform residual. The hypothesis
already includes cancellation of any common linear correction. -/
theorem two_marginal {P₁ Q₁ P₂ Q₂ : FiniteLaw} {ρ R : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1)
    (step : ∀ F G : Jet, F.Controls u w → G.Controls u w →
      ∃ H K : Jet, H.Controls (fun x => ρ*u x) (fun x => ρ*w x) ∧
        K.Controls (fun x => ρ*u x) (fun x => ρ*w x) ∧
        |(action P₁ Q₁ F - action P₂ Q₂ G) - (action P₁ Q₁ H - action P₂ Q₂ K)| ≤ R) :
    disc P₁ Q₁ + disc P₂ Q₂ ≤ a⁻¹ * R / (1-ρ) := by
  let D := Weighted P₁ Q₁ u w + Weighted P₂ Q₂ u w
  have hd : D ≤ R + ρ * D := by
    apply e.pair_le
    intro F G hf hg
    obtain ⟨H, K, hh, hk, hr⟩ := step F G hf hg
    have h₁ := (abs_le.mp (e.weighted_action_le (P := P₁) (Q := Q₁) hρ hh)).2
    have h₂ := (abs_le.mp (e.weighted_action_le (P := P₂) (Q := Q₂) hρ hk)).1
    dsimp [D]
    linarith [(abs_le.mp hr).2]
  have hD : D ≤ R / (1-ρ) := (le_div_iff₀ (sub_pos.mpr hρ')).mpr (by linarith)
  refine (add_le_add (e.disc_le_weighted P₁ Q₁) (e.disc_le_weighted P₂ Q₂)).trans ?_
  rw [← add_div, div_eq_inv_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hD (inv_pos.mpr e.pos).le

end Envelopes
end SparseLaw.MessageLaw
