module

public import SparseLaw.Slope.InsertionRadial
public import SparseLaw.Slope.Variable

@[expose] public section


/-! # Fixed-price comparison of inserted values -/

noncomputable section
namespace SparseLaw.Slope
open MessageLaw

def Values (E : ℝ) (J I : Jet) : Prop :=
  ∀ x : ℝ, 0 ≤ x → |J.val x - I.val x| ≤ E*(1+x^4)

private lemma shift_four {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    1+(x+z)^4 ≤ 16*(1+z^4)*(1+x^4) := by
  rcases le_total x z with h | h
  · have a := pow_le_pow_left₀ (add_nonneg hx hz) (show x+z ≤ 2*z by linarith) 4
    linarith [show 0 ≤ x^4 by positivity, show 0 ≤ z^4 by positivity,
      show 0 ≤ z^4*x^4 by positivity]
  · have a := pow_le_pow_left₀ (add_nonneg hx hz) (show x+z ≤ 2*x by linarith) 4
    linarith [show 0 ≤ x^4 by positivity, show 0 ≤ z^4 by positivity,
      show 0 ≤ z^4*x^4 by positivity]

private lemma average {P : FiniteLaw} {M c : ℝ} {f g : ℝ → ℝ}
    (hm : P.E (fun x => x^4) ≤ M) (hc : 0 ≤ c)
    (h : ∀ x, 0 ≤ x → |f x - g x| ≤ c*(1+x^4)) :
    |P.E f - P.E g| ≤ c*(1+M) := by
  rw [← P.sub]
  refine (P.abs_le h).trans ?_
  rw [P.mul c (fun x => 1+x^4), P.add (fun _ => 1) (fun x => x^4), P.const]
  exact mul_le_mul_of_nonneg_left (by gcongr) hc

private def Slice (C : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ T : Jet, (∀ y, 0 ≤ y → T.val y = f y) ∧ T.Bound C

private lemma Slice.diff {C : ℝ} {f : ℝ → ℝ} (h : Slice C f) (hc : 0 < C)
    (P Q : FiniteLaw) : |P.E f - Q.E f| ≤ C * disc P Q := by
  obtain ⟨T, ht, hb⟩ := h
  rw [← P.congr ht, ← Q.congr ht]
  exact action_le hc hb

private def pairVal (S U : FiniteLaw) (z : ℝ) (F : ℝ → ℝ → ℝ) :=
  S.E (fun x => U.E (F (x+z)))

private lemma comparePair {C L M E z : ℝ} (hc : 0 < C) (hl : 0 < L) (hm : 1 ≤ M)
    (he : 0 ≤ E) (hz : 0 ≤ z) {S U S' U' : FiniteLaw}
    (hu : U.E (fun x => x^4) ≤ M) (hs' : S'.E (fun x => x^4) ≤ M)
    (hu' : U'.E (fun x => x^4) ≤ M) (F G : ℝ → ℝ → ℝ)
    (hx : ∀ y, 0 ≤ y → Slice (C*(1+y^4)*(1+z^4)) (fun x => F (x+z) y))
    (hy : ∀ x, 0 ≤ x → Slice (C*(1+x^4)) (F x))
    (hv : ∀ x y, 0 ≤ x → 0 ≤ y → |F x y - G x y| ≤ E*L*(1+x^4)*(1+y^4)) :
    |pairVal S U z F - pairVal S' U' z G| ≤
      (16*L*(1+M)^2 + C*(1+M) + 16*C*(1+M)) *
      (E + disc S S' + disc U U') * (1+z^4) := by
  have hM : 0 < M := by linarith
  have a := disc_nonneg S S'
  have b := disc_nonneg U U'
  have h₁ : |pairVal S U z F - pairVal S' U z F| ≤
      C*(1+M)*disc S S'*(1+z^4) := by
    unfold pairVal
    rw [S.swap U (fun x => F (x+z)), S'.swap U (fun x => F (x+z))]
    rw [show C*(1+M)*disc S S'*(1+z^4) = C*disc S S'*(1+z^4)*(1+M) by ring]
    apply average hu (by positivity)
    intro y hy'
    exact ((hx y hy').diff (by positivity) S S').trans (by ring_nf; exact le_rfl)
  have h₂ : |pairVal S' U z F - pairVal S' U' z F| ≤
      16*C*(1+M)*disc U U'*(1+z^4) := by
    rw [show 16*C*(1+M)*disc U U'*(1+z^4) = 16*C*disc U U'*(1+z^4)*(1+M) by ring]
    apply average hs' (by positivity)
    intro x h
    refine ((hy (x+z) (by positivity)).diff (by positivity) U U').trans ?_
    calc
      _ ≤ C*(16*(1+z^4)*(1+x^4))*disc U U' := by gcongr; exact shift_four h hz
      _ = _ := by ring
  have h₃ : |pairVal S' U' z F - pairVal S' U' z G| ≤
      16*L*(1+M)^2*E*(1+z^4) := by
    rw [show 16*L*(1+M)^2*E*(1+z^4) = 16*L*E*(1+z^4)*(1+M)*(1+M) by ring]
    apply average hs' (by positivity)
    intro x h
    refine (average hu' (by positivity) (fun y hy' => hv (x+z) y (by positivity) hy')).trans ?_
    calc
      _ ≤ E*L*(16*(1+z^4)*(1+x^4))*(1+M) := by gcongr; exact shift_four h hz
      _ = _ := by ring
  refine (abs_sub_le _ (pairVal S' U z F) _).trans
    ((add_le_add h₁ ((abs_sub_le _ (pairVal S' U' z F) _).trans (add_le_add h₂ h₃))).trans ?_)
  have h₄ : disc S S' ≤ E + disc S S' + disc U U' := by linarith
  have h₅ : disc U U' ≤ E + disc S S' + disc U U' := by linarith
  have h₆ : E ≤ E + disc S S' + disc U U' := by linarith
  rw [← add_assoc, add_comm _ (16*L*(1+M)^2*E*(1+z^4))]
  simp only [add_mul, add_assoc]
  exact add_le_add (by gcongr; linarith) (add_le_add (by gcongr; linarith) (by gcongr; linarith))

private lemma outWeight {l p x y : ℝ} (hl : 0 < l) (hp : l ≤ p)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1 + (out p x y)^4 ≤ (1+l⁻¹^4)*(1+x^4)*(1+y^4) := by
  have h := (out_le (hl.trans_le hp) hx hy).trans (div_le_div_of_nonneg_left hx hl hp)
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
    (show 1 ≤ 1+y^4 by exact le_add_of_nonneg_right (by positivity)))
  have a := pow_le_pow_left₀ (out_nonneg (hl.trans_le hp) hx hy) h 4
  rw [div_eq_mul_inv, mul_pow] at a
  linarith [show 0 ≤ l⁻¹^4 by positivity, show 0 ≤ x^4 by positivity]

private lemma responsePair (d p : ℝ) (hd : 0 < d) (hp : 0 < p)
    (S U : FiniteLaw) (J : Jet) (t : ℝ) :
    (response d p hd hp S U J (J.scale (-1))).val t =
      d*(pairVal S U (t/d) (fun x y => J.val (out p x y)) +
        pairVal S U (t/d) (fun x y => J.val (out p y x))) := by
  rw [response_val]
  simp only [pairVal, A, MessageLaw.B, Jet.scale, neg_one_mul, sub_neg_eq_add, FiniteLaw.add]

/-- A common constant controls the two inserted jets and both unshifted
expectations. The price is shared by the two pairs of laws. -/
theorem values_bound {d l M B : ℝ} (hd : 1 < d) (hl : 0 < l) (hM : 1 ≤ M) (hB : 0 < B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {p : ℝ} (hp : l ≤ p) {S U S' U' : FiniteLaw}
      (_hs : S.E (fun x => x^4) ≤ M) (_hu : U.E (fun x => x^4) ≤ M)
      (_hs' : S'.E (fun x => x^4) ≤ M) (_hu' : U'.E (fun x => x^4) ≤ M)
      {J I : Jet} (_hJ : J.Bound B) (_hI : I.Bound B) {E : ℝ}, 0 ≤ E → Values E J I →
      let r := C*(E + disc S S' + disc U U')
      let h := hl.trans_le hp
      let dp := zero_lt_one.trans hd
      Values r (response d p dp h S U J (J.scale (-1)))
        (response d p dp h S' U' I (I.scale (-1))) ∧
      Values r (fluxJet d p dp h S U) (fluxJet d p dp h S' U') ∧
      |S.E (fun x => U.E (fun y => J.val (out p x y))) -
        S'.E (fun x => U'.E (fun y => I.val (out p x y)))| ≤ r ∧
      |radial p S U - radial p S' U'| ≤ r := by
  obtain ⟨C,hc,ht⟩ := variable_bound hl hB
  let L := 1+l⁻¹^4
  let K := 16*L*(1+M)^2 + C*(1+M) + 16*C*(1+M)
  have hL : 0 < L := by unfold L; positivity
  have hC := zero_lt_one.trans_le hc
  have hm := zero_lt_one.trans_le hM
  have dp := zero_lt_one.trans hd
  have hk : 0 < K := by unfold K; positivity
  refine ⟨1+2*d*K, le_add_of_nonneg_right (by positivity), ?_⟩
  intro p hp S U S' U' _ hu hs' hu' J I hJ _ E he hv
  let R := E + disc S S' + disc U U'
  have a := disc_nonneg S S'
  have b := disc_nonneg U U'
  have hr : 0 ≤ R := by unfold R; positivity
  have test := ht J hJ p hp
  have first (z : ℝ) (hz : 0 ≤ z) :
      |pairVal S U z (fun x y => J.val (out p x y)) -
       pairVal S' U' z (fun x y => I.val (out p x y))| ≤ K*R*(1+z^4) := by
    apply comparePair hC hL hM he hz hu hs' hu'
    · exact fun y hy => test y z hy hz _ (Or.inl rfl)
    · intro x hx
      simpa only [Slice, zero_pow (by decide : 4 ≠ 0), add_zero, mul_one] using
        test x 0 hx le_rfl _ (Or.inr (Or.inl rfl))
    · intro x y hx hy
      refine (hv _ (out_nonneg (hl.trans_le hp) hx hy)).trans ?_
      exact (mul_le_mul_of_nonneg_left (outWeight hl hp hx hy) he).trans (by
        unfold L; ring_nf; exact le_rfl)
  have second (z : ℝ) (hz : 0 ≤ z) :
      |pairVal S U z (fun x y => J.val (out p y x)) -
       pairVal S' U' z (fun x y => I.val (out p y x))| ≤ K*R*(1+z^4) := by
    apply comparePair hC hL hM he hz hu hs' hu'
    · exact fun y hy => test y z hy hz _ (Or.inr (Or.inl rfl))
    · intro x hx
      simpa only [Slice, zero_pow (by decide : 4 ≠ 0), add_zero, mul_one] using
        test x 0 hx le_rfl _ (Or.inl rfl)
    · intro x y hx hy
      refine (hv _ (out_nonneg (hl.trans_le hp) hy hx)).trans ?_
      exact (mul_le_mul_of_nonneg_left (outWeight hl hp hy hx) he).trans (by
        unfold L; ring_nf; exact le_rfl)
  have rad (z : ℝ) (hz : 0 ≤ z) :
      |pairVal S U z (fun x y => p/(p+y*x)) -
       pairVal S' U' z (fun x y => p/(p+y*x))| ≤ K*R*(1+z^4) := by
    apply comparePair hC hL hM he hz hu hs' hu'
    · exact fun y hy => test y z hy hz _ (Or.inr (Or.inr rfl))
    · intro x hx
      simpa only [Slice, zero_pow (by decide : 4 ≠ 0), add_zero, mul_one, mul_comm x] using
        test x 0 hx le_rfl _ (Or.inr (Or.inr rfl))
    · intro x y hx hy
      rw [sub_self, abs_zero]
      positivity
  have scale (t : ℝ) (ht' : 0 ≤ t) :
      2*d*(K*R*(1+(t/d)^4)) ≤ (1+2*d*K)*R*(1+t^4) := by
    calc
      _ = 2*d*K*R*(1+(t/d)^4) := by ring
      _ ≤ _ := by
        have h : t/d ≤ t := div_le_self ht' hd.le
        gcongr
        exact le_add_of_nonneg_left zero_le_one
  have small : K*R ≤ (1+2*d*K)*R := by
    gcongr
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht'
    rw [responsePair, responsePair, ← mul_sub, abs_mul, abs_of_pos dp, add_sub_add_comm]
    refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add (first (t/d) (by positivity)) (second (t/d) (by positivity)))) dp.le).trans ?_
    exact le_trans (by ring_nf; exact le_rfl) (scale t ht')
  · intro t ht'
    rw [fluxJet_val, fluxJet_val, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2*d)]
    exact (mul_le_mul_of_nonneg_left (rad (t/d) (by positivity)) (by positivity)).trans (scale t ht')
  · simpa only [pairVal, add_zero, zero_pow (by decide : 4 ≠ 0), mul_one] using
      (first 0 le_rfl).trans (by simpa using small : K*R*(1+(0:ℝ)^4) ≤ (1+2*d*K)*R)
  · simpa only [radial, pairVal, add_zero, zero_pow (by decide : 4 ≠ 0), mul_one] using
      (rad 0 le_rfl).trans (by simpa using small : K*R*(1+(0:ℝ)^4) ≤ (1+2*d*K)*R)

end SparseLaw.Slope
