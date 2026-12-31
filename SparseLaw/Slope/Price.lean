module

public import SparseLaw.MessageLaw.Radial

@[expose] public section


/-! # Uniform price derivatives at fixed input law -/

noncomputable section
namespace SparseLaw.Slope
open MessageLaw

def priceMap (J : Jet) (S : FiniteLaw) (q : ℝ) :=
  S.E fun x => S.E fun y => J.val (out q x y)

lemma priceMap_eq (J : Jet) (S : FiniteLaw) {q : ℝ} (hq : 0 < q) :
    priceMap J S q = (update q hq S S).E J.val := rfl

private def PriceBounds (l C : ℝ) (f g h : ℝ → ℝ) : Prop :=
  ∀ p, l ≤ p → HasDerivAt f (g p) p ∧ HasDerivAt g (h p) p ∧ |g p| ≤ C ∧ |h p| ≤ C

variable {l C B x y : ℝ}

private lemma price_avg (S : FiniteLaw) (F G H : ℝ → ℝ → ℝ → ℝ) (w : ℝ → ℝ)
    (hw : S.E w ≤ C)
    (hb : ∀ x y, 0 ≤ x → 0 ≤ y → PriceBounds l (w x) (F x y) (G x y) (H x y)) :
    PriceBounds l C (fun p => S.E fun x => S.E fun y => F x y p)
      (fun p => S.E fun x => S.E fun y => G x y p)
      (fun p => S.E fun x => S.E fun y => H x y p) := by
  intro p hp
  have b := fun x y hx hy => hb x y hx hy p hp
  refine ⟨S.hasDeriv fun x hx => S.hasDeriv fun y hy => (b x y hx hy).1,
    S.hasDeriv fun x hx => S.hasDeriv fun y hy => (b x y hx hy).2.1, ?_, ?_⟩
  · refine le_trans (S.abs_le ?_) hw
    intro x hx
    exact (S.abs_le (g := fun _ => w x) fun y hy => (b x y hx hy).2.2.1).trans
      (S.const _).le
  · refine le_trans (S.abs_le ?_) hw
    intro x hx
    exact (S.abs_le (g := fun _ => w x) fun y hy => (b x y hx hy).2.2.2).trans
      (S.const _).le

private lemma price_expand {f g h : ℝ → ℝ} (hb : PriceBounds l C f g h)
    (hc : 0 ≤ C) {q t : ℝ} (hq : l ≤ q) (ht : l ≤ t) :
    |f t - f q - (t-q)*g q| ≤ C*(t-q)^2 ∧ |f t - f q| ≤ C*|t-q| := by
  have lip (F G : ℝ → ℝ) (hd : ∀ z, l ≤ z → HasDerivAt F (G z) z ∧ |G z| ≤ C)
      (z : ℝ) (hz : l ≤ z) : |F z - F q| ≤ C*|z-q| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Ici l).norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (f' := G)
        (C := C) (fun u hu => (hd u hu).1.hasDerivWithinAt)
        (fun u hu => by rw [Real.norm_eq_abs]; exact (hd u hu).2) hq hz
  refine ⟨?_, lip f g (fun z hz => ⟨(hb z hz).1, (hb z hz).2.2.1⟩) t ht⟩
  have low (z : ℝ) (hz : z ∈ Set.uIcc q t) : l ≤ z := (le_inf hq ht).trans hz.1
  have b := (convex_uIcc q t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => f z - f q - (z-q)*g q) (f' := fun z => g z - g q) (C := C*|t-q|)
    (fun z hz => by
      have d := ((hb z (low z hz)).1.sub_const (f q)).sub
        (((hasDerivAt_id' z).sub_const q).mul_const (g q))
      rw [one_mul] at d
      exact d.hasDerivWithinAt)
    (fun z hz => by
      rw [Real.norm_eq_abs]
      refine (lip g h (fun u hu => ⟨(hb u hu).2.1, (hb u hu).2.2.2⟩) z (low z hz)).trans
        (mul_le_mul_of_nonneg_left ?_ hc)
      rcases Set.mem_uIcc.mp hz with hz | hz <;> rw [abs_le] <;>
        constructor <;> linarith [le_abs_self (t-q), neg_le_abs (t-q), hz.1, hz.2])
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] using b

private lemma radial_price (hl : 0 < l) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    PriceBounds l (1/l + 2/l^2) (fun p => p/(p+y*x))
      (fun p => y*x/(p+y*x)^2) (fun p => -(2*(y*x)/(p+y*x)^3)) := by
  intro p hp
  have hp' := hl.trans_le hp
  have hd : 0 < p+y*x := by positivity
  have dl : l ≤ p+y*x := hp.trans (le_add_of_nonneg_right (by positivity))
  have d := (hasDerivAt_id' p).add_const (y*x)
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert (hasDerivAt_id' p).div d hd.ne' using 1
    ring
  · convert (hasDerivAt_const p (y*x)).div (d.pow 2) (pow_pos hd 2).ne' using 1
    norm_num
    field_simp
  · dsimp only
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ (p+y*x)/(p+y*x)^2 := by gcongr; linarith
      _ = 1/(p+y*x) := by field_simp
      _ ≤ 1/l := by gcongr
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · rw [abs_neg, abs_of_nonneg (by positivity)]
    calc
      _ ≤ 2*(p+y*x)/(p+y*x)^3 := by gcongr; linarith
      _ = 2/(p+y*x)^2 := by field_simp
      _ ≤ 2/l^2 := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

private def coeff (l B : ℝ) := B/l^2 + B/l^3 + (B/l^4 + 2*B/l^3 + 2*B/l^4)

private lemma map_price (hl : 0 < l) (hB : 0 < B) {J : Jet} (hJ : J.Bound B)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    PriceBounds l (coeff l B * (1+x^2)) (fun p => J.val (out p x y))
      (fun p => J.slope (out p x y) * (-(x/(p+y*x)^2)))
      (fun p => J.curv (out p x y) * (-(x/(p+y*x)^2))^2 +
        J.slope (out p x y) * (2*x/(p+y*x)^3)) := by
  intro p hp
  have hp' := hl.trans_le hp
  have hd : 0 < p+y*x := by positivity
  have dl : l ≤ p+y*x := hp.trans (le_add_of_nonneg_right (by positivity))
  have d := (hasDerivAt_id' p).add_const (y*x)
  have e : HasDerivAt (fun z => out z x y) (-(x/(p+y*x)^2)) p := by
    unfold out
    convert (hasDerivAt_const p x).div d hd.ne' using 1
    ring
  have e' : HasDerivAt (fun z => -(x/(z+y*x)^2)) (2*x/(p+y*x)^3) p := by
    convert ((hasDerivAt_const p x).div (d.pow 2) (pow_pos hd 2).ne').neg using 1
    norm_num
    field_simp
  have ho := out_nonneg hp' hx hy
  have hs : |J.slope (out p x y)| ≤ B*(1+x/l) := by
    refine (hJ _ ho).1.trans ?_
    unfold out
    dsimp only
    gcongr
  have hx1 : x ≤ 1+x^2 := by nlinarith [sq_nonneg (x-1)]
  have hx2 : x^2 ≤ 1+x^2 := by linarith
  dsimp only
  refine ⟨(J.first _ ho).comp p e, ?_, ?_, ?_⟩
  · convert ((J.second _ ho).comp p e).mul e' using 1
    · rfl
    · simp only [Function.comp_apply, sq, mul_assoc]
  · rw [abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ x/(p+y*x)^2 by positivity)]
    calc
      _ ≤ B*(1+x/l)*(x/l^2) := by gcongr
      _ = B/l^2*x + B/l^3*x^2 := by ring
      _ ≤ B/l^2*(1+x^2) + B/l^3*(1+x^2) := by gcongr
      _ = (B/l^2+B/l^3)*(1+x^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (by positivity)
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg (show 0 ≤ x/(p+y*x)^2 by positivity),
      abs_of_nonneg (show 0 ≤ 2*x/(p+y*x)^3 by positivity)]
    have hc := (hJ _ ho).2
    calc
      _ ≤ B*(x/l^2)^2 + B*(1+x/l)*(2*x/l^3) := by gcongr
      _ = B/l^4*x^2 + 2*B/l^3*x + 2*B/l^4*x^2 := by ring
      _ ≤ B/l^4*(1+x^2) + 2*B/l^3*(1+x^2) + 2*B/l^4*(1+x^2) := by gcongr
      _ = (B/l^4 + 2*B/l^3 + 2*B/l^4)*(1+x^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
        (by positivity)

/-- At fixed input law the test expectation and radial mass admit uniform
first-order expansions on the whole price half-line. -/
theorem price_taylor {l M B : ℝ} (hl : 0 < l) (hM : 1 ≤ M) (hB : 0 < B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (J : Jet), J.Bound B → ∀ S : FiniteLaw,
      S.E (fun x => x^2) ≤ M → ∀ q : ℝ, l ≤ q →
      ∀ f ∈ ({priceMap J S, fun p => radial p S S} : Set (ℝ → ℝ)),
      ∃ a : ℝ, |a| ≤ C ∧ ∀ t : ℝ, l ≤ t →
        |f t - f q - (t-q)*a| ≤ C*(t-q)^2 ∧ |f t - f q| ≤ C*|t-q| := by
  let C := max M (max (coeff l B * (1+M)) (1/l + 2/l^2))
  have hc : 1 ≤ C := hM.trans (le_max_left _ _)
  refine ⟨C, hc, ?_⟩
  intro J hJ S hS q hq f hf
  have bounds : ∃ g h, PriceBounds l C f g h := by
    rcases hf with rfl | hf
    · have hw : S.E (fun x => coeff l B * (1+x^2)) ≤ C := by
        rw [S.mul, S.add, S.const]
        have hk : 0 ≤ coeff l B := by unfold coeff; positivity
        exact (mul_le_mul_of_nonneg_left (add_le_add_right hS 1) hk).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      exact ⟨_, _, price_avg S _ _ _ _ hw (fun _ _ hx hy => map_price hl hB hJ hx hy)⟩
    · obtain rfl := Set.mem_singleton_iff.mp hf
      have hw : S.E (fun _ => 1/l + 2/l^2) ≤ C := by
        rw [S.const]
        exact (le_max_right _ _).trans (le_max_right _ _)
      exact ⟨_, _, price_avg S _ _ _ _ hw (fun _ _ hx hy => radial_price hl hx hy)⟩
  obtain ⟨g,h,hb⟩ := bounds
  exact ⟨g q, (hb q hq).2.2.1, fun _ ht => price_expand hb (by linarith) hq ht⟩

end SparseLaw.Slope
