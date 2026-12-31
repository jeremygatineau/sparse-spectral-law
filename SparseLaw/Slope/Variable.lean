module

public import SparseLaw.MessageLaw.Response

@[expose] public section


/-! # Varying one input of a message or radial test -/

noncomputable section
namespace SparseLaw.Slope
open MessageLaw

variable {p x z : ℝ}

/-- All three inner functions have the same denominator. -/
private def frac (hp : 0 < p) (hx : 0 ≤ x) (hz : 0 ≤ z) (a b : ℝ) : Jet where
  val y := (a*(y+z)+b)/(p+x*(y+z))
  slope y := (a*p-b*x)/(p+x*(y+z))^2
  curv y := -2 * (x/(p+x*(y+z))) * ((a*p-b*x)/(p+x*(y+z))^2)
  first y hy := by
    have h := (hasDerivAt_id' y).add_const z
    have hd : 0 < p+x*(y+z) := by positivity
    convert ((h.const_mul a).add_const b).div ((h.const_mul x).const_add p) hd.ne' using 1
    ring
  second y hy := by
    have h := (((hasDerivAt_id' y).add_const z).const_mul x).const_add p
    have hd : 0 < p+x*(y+z) := by positivity
    convert (hasDerivAt_const y (a*p-b*x)).div (h.pow 2) (pow_pos hd 2).ne' using 1
    norm_num
    field_simp

private lemma fourth (t : ℝ) : (1+t)^4 ≤ 16*(1+t^4) := by
  nlinarith [sq_nonneg (1-t), sq_nonneg (1-t^2),
    mul_nonneg (sq_nonneg (1-t)) (sq_nonneg (1+t))]

private lemma compose {R M : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M)
    (hp : 0 < p) (hx : 0 ≤ x) (hz : 0 ≤ z) (a b : ℝ) (J : Jet) (hJ : J.Bound M)
    (h : ∀ y, 0 ≤ y →
      let T := frac hp hx hz a b
      0 ≤ T.val y ∧ |T.slope y| ≤ R^2 ∧
      1 + T.val y ≤ 2*R*(1+z)*(1+y) ∧
      (1 + T.val y)*(x/(p+x*(y+z))) ≤ 2*R^2) :
    ∃ T : Jet, (∀ y, 0 ≤ y → T.val y = J.val ((frac hp hx hz a b).val y)) ∧
      T.Bound (5*M*R^4*(1+z)) := by
  let T := frac hp hx hz a b
  refine ⟨J.comp T (fun y hy => (h y hy).1), fun _ _ => rfl, ?_⟩
  intro y hy
  obtain ⟨hv,hs,hu,hw⟩ := h y hy
  obtain ⟨hj,hk⟩ := hJ _ hv
  have hr : 0 ≤ R := by linarith
  have ht : 0 ≤ T.val y := hv
  change |J.slope (T.val y) * T.slope y| ≤ _ ∧
    |J.curv (T.val y) * T.slope y ^ 2 + J.slope (T.val y) * T.curv y| ≤ _
  constructor
  · rw [abs_mul]
    calc
      _ ≤ M*(2*R*(1+z)*(1+y))*R^2 := by
        exact mul_le_mul (hj.trans (mul_le_mul_of_nonneg_left hu hM)) hs
          (abs_nonneg _) (by positivity)
      _ = 2*M*R^3*(1+z)*(1+y) := by ring
      _ ≤ _ := by dsimp only; gcongr <;> norm_num
  · refine (abs_add_le _ _).trans ?_
    have hc : T.curv y = -2 * (x/(p+x*(y+z))) * T.slope y := rfl
    rw [hc, abs_mul, abs_pow, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ x/(p+x*(y+z))), abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ M*(R^2)^2 + M*(1+T.val y)*(2*(x/(p+x*(y+z)))*R^2) := by
        change |T.slope y| ≤ R^2 at hs
        gcongr
      _ = M*R^4 + 2*M*((1+T.val y)*(x/(p+x*(y+z))))*R^2 := by ring
      _ ≤ M*R^4 + 2*M*(2*R^2)*R^2 := by gcongr
      _ = 5*M*R^4 := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)

/-- Uniform even for arbitrarily large prices. -/
theorem variable_bound {l B : ℝ} (hl : 0 < l) (hB : 0 < B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (J : Jet), J.Bound B → ∀ (p : ℝ), l ≤ p →
      ∀ (x z : ℝ), 0 ≤ x → 0 ≤ z →
      ∀ f ∈ ({fun y => J.val (out p (y+z) x), fun y => J.val (out p x (y+z)),
        fun y => p/(p+x*(y+z))} : Set (ℝ → ℝ)),
      ∃ T : Jet, (∀ y, 0 ≤ y → T.val y = f y) ∧ T.Bound (C*(1+x^4)*(1+z^4)) := by
  let L := 1 + 1/l
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  let C := 1 + 5*(1+B)*L^4*16*16
  refine ⟨C, le_add_of_nonneg_right (by positivity), ?_⟩
  intro J hJ p hpl x z hx hz f hf
  have hp := hl.trans_le hpl
  let R := L*(1+x)
  have hr : L ≤ R := le_mul_of_one_le_right (by linarith) (by linarith)
  have hR := hL.trans hr
  have hr2 : R ≤ R^2 := by nlinarith
  have hcost : 5*(1+B)*R^4*(1+z) ≤ C*(1+x^4)*(1+z^4) := by
    have hz4 : 1+z ≤ (1+z)^4 := by
      simpa using pow_le_pow_right₀ (show 1 ≤ 1+z by linarith) (show 1 ≤ 4 by decide)
    unfold R
    rw [mul_pow]
    calc
      _ ≤ 5*(1+B)*(L^4*(16*(1+x^4)))*(16*(1+z^4)) := by
        have := hz4.trans (fourth z)
        have := fourth x
        gcongr
      _ ≤ _ := by unfold C; nlinarith [mul_nonneg (sq_nonneg (x^2)) (sq_nonneg (z^2))]
  suffices ∃ T : Jet, (∀ y, 0 ≤ y → T.val y = f y) ∧ T.Bound (5*(1+B)*R^4*(1+z)) by
    obtain ⟨T,ht,h⟩ := this
    exact ⟨T,ht,Jet.controls_plain h (fun y hy =>
      mul_le_mul_of_nonneg_right hcost (by positivity)) (fun _ _ => hcost)⟩
  have hj : J.Bound (1+B) := Jet.controls_plain hJ
    (fun y hy => mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (fun _ _ => by linarith)
  have hd (y : ℝ) (hy : 0 ≤ y) :
      let D := p+x*(y+z)
      0 < D ∧ p/D ≤ 1 ∧ 1/D ≤ R ∧ x/D ≤ R := by
    let D := p+x*(y+z)
    have h : p ≤ D := le_add_of_nonneg_right (by positivity)
    have h' := hp.trans_le h
    have hi : 1/D ≤ L := (one_div_le_one_div_of_le hl (hpl.trans h)).trans (by unfold L; linarith)
    refine ⟨h', (div_le_one h').2 h, hi.trans hr, ?_⟩
    change x/D ≤ R
    rw [div_eq_mul_one_div, mul_comm]
    unfold R
    gcongr
    linarith
  have hs (y : ℝ) (hy : 0 ≤ y) (t : ℝ) (ht : t ≤ R) :
      1+t ≤ 2*R*(1+z)*(1+y) := by
    exact (show 1+t ≤ 2*R by linarith).trans
      ((le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 1+z)).trans
        (le_mul_of_one_le_right (by positivity) (by linarith)))
  have fixed (b : ℝ) (hb : 0 ≤ b) (K : Jet) (hk : K.Bound (1+B))
      (hu : ∀ y, 0 ≤ y → b/(p+x*(y+z)) ≤ R) :
      ∃ T : Jet, (∀ y, 0 ≤ y → T.val y = K.val (b/(p+x*(y+z)))) ∧
        T.Bound (5*(1+B)*R^4*(1+z)) := by
    have e := compose hR (by positivity : 0 ≤ 1+B) hp hx hz 0 b K hk
    simp only [frac, zero_mul, zero_add, zero_sub] at e
    apply e
    intro y hy
    obtain ⟨_,_,_,hv⟩ := hd y hy
    have ht := hu y hy
    refine ⟨by positivity, ?_, hs y hy _ ht, ?_⟩
    · rw [neg_div, abs_neg, abs_of_nonneg (by positivity), sq, ← div_mul_div_comm, sq]
      exact mul_le_mul ht hv (by positivity) (by linarith)
    · calc
        _ ≤ 2*R*R := mul_le_mul (by linarith) hv (by positivity) (by positivity)
        _ = _ := by ring
  rcases hf with rfl | rfl | hf
  · have e := compose hR (by positivity : 0 ≤ 1+B) hp hx hz 1 0 J hj
    simp only [frac, one_mul, add_zero, zero_mul, sub_zero] at e
    apply e
    intro y hy
    obtain ⟨h,hpD,hi,hu⟩ := hd y hy
    let D := p+x*(y+z)
    change 0 < D at h
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · rw [abs_of_nonneg (by positivity)]
      calc
        _ = p/D*(1/D) := by rw [div_mul_div_comm, mul_one, sq]
        _ ≤ R*R := mul_le_mul (hpD.trans hR) hi (by positivity) (by linarith)
        _ = _ := by ring
    · have ht : (y+z)/D ≤ R*(1+z)*(1+y) := by
        rw [div_eq_mul_one_div, mul_comm, mul_assoc]
        exact mul_le_mul hi (by nlinarith) (by positivity) (by linarith)
      have : 1 ≤ R*(1+z)*(1+y) := by
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hR
          (by linarith)) (by linarith)
      change 1+(y+z)/D ≤ _
      linarith
    · have hv : (y+z)/D*x ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one h]
        unfold D
        nlinarith
      calc
        _ = x/D + ((y+z)/D*x)*(1/D) := by unfold D; ring
        _ ≤ R + 1*R := add_le_add hu (mul_le_mul hv hi (by positivity) (by linarith))
        _ ≤ _ := by linarith
  · simp only [out, mul_comm (_ + z) x]
    exact fixed x hx J hj (fun y hy => (hd y hy).2.2.2)
  · rw [Set.mem_singleton_iff] at hf
    subst f
    have hk : Jet.plain.Bound (1+B) := Jet.controls_plain Jet.plain_bound
      (fun y hy => mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (fun _ _ => by linarith)
    exact fixed p hp.le Jet.plain hk (fun y hy => (hd y hy).2.1.trans hR)

end SparseLaw.Slope
