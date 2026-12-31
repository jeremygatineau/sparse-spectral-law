module

public import SparseLaw.MessageLaw.Weight

@[expose] public section


/-! # Uniform gain from the unchanged side of the response -/

noncomputable section
namespace SparseLaw.MessageLaw.Bounds
open Loss (ind)

variable {d q s u t δ x : ℝ}

private lemma gain_lower (hd : 0 < d) (hq : 0 < q) (hdq : 1 < d*q)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (ht : 0 ≤ t) (hδ : 0 < δ) (hx : 0 ≤ x) :
    a d q s u t * x * (s / (q+u*(s+t/d))) / (A d q s u t + δ) ≤
      a d q s u t*x - (t+δ)*(a d q s u t ^ 2*(x/(A d q s u t+δ))) := by
  let L := q+u*(s+t/d)
  have hL : q ≤ L := le_add_of_nonneg_right (by positivity)
  have hp := hq.trans_le hL
  have ha : a d q s u t ≤ 1 :=
    (a_le hd hq hs hu ht).trans (div_le_self zero_le_one hdq.le)
  have hb : a d q s u t ≤ 1/(d*L) := by
    change q/(d*L^2) ≤ _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hL (mul_pos hd hp).le]
  have h : s/L ≤ A d q s u t + δ - (t+δ)*a d q s u t := by
    change s/L ≤ (s+t/d)/L + δ - _
    rw [add_div, show t/d/L = t*(1/(d*L)) by field_simp]
    linarith only [mul_le_mul_of_nonneg_left hb ht, mul_le_mul_of_nonneg_left ha hδ.le]
  have hA := A_nonneg hd hq hs hu ht
  have hax := mul_nonneg (a_nonneg hd hq s u t) hx
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hax)
    (add_nonneg hA hδ.le)).trans_eq ?_
  field_simp

lemma gain_nonneg (hd : 0 < d) (hq : 0 < q) (hdq : 1 < d*q)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (ht : 0 ≤ t) (hδ : 0 < δ) (hx : 0 ≤ x) :
    0 ≤ a d q s u t*x - (t+δ)*(a d q s u t ^ 2*(x/(A d q s u t+δ))) := by
  have := A_nonneg hd hq hs hu ht
  have := a_nonneg hd hq s u t
  exact le_trans (by positivity) (gain_lower hd hq hdq hs hu ht hδ hx)

private lemma window (D : Bounds) :
    ∃ R m : ℝ, 0 < R ∧ 0 < m ∧ ∀ {S : FiniteLaw}, D.Input S →
      m ≤ S.E (fun x => ind (D.c ≤ x ∧ x ≤ R)) := by
  have he := sub_pos.mpr ((D.he'.trans D.hl).trans D.hl')
  have hm := D.Mp
  let R := 4*D.M/(1-D.e)
  have hR : 0 < R := by unfold R; positivity
  refine ⟨R, (1-D.e)/2, hR, by positivity, ?_⟩
  intro S hS
  have cmp (x : ℝ) (hx : 0 ≤ x) :
      1 ≤ ind (D.c ≤ x ∧ x ≤ R) + ind (x ≤ D.c) + R⁻¹ * id x := by
    rw [id_eq, ← div_eq_inv_mul]
    by_cases h : x ≤ D.c
    · simp only [ind, ite_eq_left h]
      split <;> linarith only [div_nonneg hx hR.le]
    by_cases k : x ≤ R
    · simp only [ind, ite_eq_right h, ite_eq_left (And.intro (le_of_not_ge h) k)]
      linarith only [div_nonneg hx hR.le]
    simp only [ind, ite_eq_right h, ite_eq_right (fun z : D.c ≤ x ∧ x ≤ R => k z.2), zero_add]
    exact (one_le_div hR).mpr (le_of_not_ge k)
  have h := S.mono cmp
  rw [S.const, S.add, S.add, S.mul] at h
  have tail : R⁻¹ * S.E id ≤ (1-D.e)/4 :=
    (mul_le_mul_of_nonneg_left hS.mean (inv_nonneg.mpr hR.le)).trans_eq (by
      unfold R
      field_simp)
  linarith only [h, tail, hS.small, he]

private lemma gain_average {S : FiniteLaw} {f : ℝ → ℝ} {c R m k : ℝ}
    (hm : m ≤ S.E (fun x => ind (c ≤ x ∧ x ≤ R))) (hk : 0 ≤ k)
    (hf : ∀ x, 0 ≤ x → 0 ≤ f x) (hl : ∀ x, 0 ≤ x → c ≤ x → x ≤ R → k ≤ f x) :
    k*m ≤ S.E f := by
  refine (mul_le_mul_of_nonneg_left hm hk).trans ?_
  rw [← S.mul]
  refine S.mono fun x hx => ?_
  by_cases h : c ≤ x ∧ x ≤ R
  · rw [ind, ite_eq_left h, mul_one]
    exact hl x hx h.1 h.2
  rw [ind, ite_eq_right h, mul_zero]
  exact hf x hx

theorem gain_compact (D : Bounds) {T : ℝ} (hT : 1 ≤ T) :
    ∃ g : ℝ, 0 < g ∧ ∀ {q : ℝ} {P S U : FiniteLaw}, D.Row q P S U →
      ∀ {δ t : ℝ}, 0 < δ → δ ≤ 1 → 0 ≤ t → t ≤ T →
      g ≤ D.d * S.E (fun s => U.E (fun u =>
        a D.d q s u t * W D.d P (A D.d q s u t) -
        (t+δ) * (a D.d q s u t ^ 2 * (W D.d P (A D.d q s u t) / (A D.d q s u t+δ))))) := by
  obtain ⟨R, m, hR, hm, mass⟩ := window D
  have hd := D.dp
  have hl := D.lp
  have hc := D.hc
  have ht' := zero_lt_one.trans_le hT
  let N := R+T/D.d
  let L := 1+R*N
  have hn : 0 < N := by unfold N; positivity
  have hp : 0 < L := by unfold L; positivity
  obtain ⟨w, hw, lower⟩ := D.W_compact (div_pos hn hl)
  let k := D.l/(D.d*L^2)*w*(D.c/L)/(N/D.l+1)
  have hk : 0 < k := by unfold k; positivity
  refine ⟨D.d*(k*m*m), by positivity, ?_⟩
  intro q P S U row δ t hδ hδ' ht htT
  have hq := hl.trans_le row.low
  have hdq := D.gain.trans_le (mul_le_mul_of_nonneg_left row.low hd.le)
  refine mul_le_mul_of_nonneg_left (gain_average (mass row.left) (mul_pos hk hm).le
    (fun s hs => U.nonneg fun u hu =>
      gain_nonneg hd hq hdq hs hu ht hδ (W_nonneg _ _ _)) ?_) hd.le
  intro s hs hcs hsr
  refine gain_average (mass row.right) hk.le
    (fun u hu => gain_nonneg hd hq hdq hs hu ht hδ (W_nonneg _ _ _)) ?_
  intro u hu _ hur
  have hN : s+t/D.d ≤ N := add_le_add hsr (div_le_div_of_nonneg_right htT hd.le)
  have hL : q+u*(s+t/D.d) ≤ L :=
    add_le_add row.high (mul_le_mul hur hN (by positivity) hR.le)
  have hA := A_nonneg hd hq hs hu ht
  have hA' : A D.d q s u t ≤ N/D.l :=
    (out_le hq (by positivity : 0 ≤ s+t/D.d) hu).trans
      (div_le_div₀ hn.le hN hl row.low)
  have ha : D.l/(D.d*L^2) ≤ a D.d q s u t :=
    div_le_div₀ hq.le row.low (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL 2) hd.le)
  refine le_trans ?_ (gain_lower hd hq hdq hs hu ht hδ (W_nonneg _ _ _))
  have hW := lower row.mark _ hA hA'
  have hs' := div_le_div₀ hs hcs (by positivity : 0 < q+u*(s+t/D.d)) hL
  have ha' := a_nonneg hd hq s u t
  have hw' := W_nonneg D.d P (A D.d q s u t)
  exact div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul ha hW hw.le ha') hs' (by positivity)
    (mul_nonneg ha' hw')) (by positivity) (add_le_add hA' hδ')

end SparseLaw.MessageLaw.Bounds
