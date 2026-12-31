module

public import SparseLaw.MessageLaw.Response
public import SparseLaw.MessageLaw.Fresh
public import SparseLaw.MessageLaw.Distance

@[expose] public section


/-! # Varying one list in a pair of message updates -/

noncomputable section
namespace SparseLaw.MessageLaw
open FiniteLaw

private lemma growth {J : Jet} {C x : ℝ} (hc : 0 < C) (h : J.Bound C) (hx : 0 ≤ x) :
    |J.val x - J.val 0| ≤ 2*C*(1+x^2) := by
  have H := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := x)
    (f := J.val) (f' := J.slope) (C := C*(1+x))
    (fun y hy => (J.first y hy.1).hasDerivWithinAt)
    (fun y hy => by
      rw [Real.norm_eq_abs]
      exact (h y hy.1).1.trans (mul_le_mul_of_nonneg_left
        (add_le_add_right hy.2.le _) hc.le)) x ⟨hx, le_rfl⟩
  simp only [Real.norm_eq_abs, sub_zero] at H
  apply H.trans
  nlinarith [mul_nonneg hc.le (sq_nonneg (x-1)), mul_nonneg hc.le (sq_nonneg x)]

private def pairedTest (q : ℝ) (U : FiniteLaw) (F G : Jet) (x : ℝ) :=
  U.E (fun u => F.val (out q x u) - G.val (out q u x))

private lemma paired_growth {l q M C : ℝ} (hl : 0 < l) (hq : l ≤ q) (hm : 0 < M)
    (hc : 0 < C) {U : FiniteLaw} (hu : U.E (fun u => u^2) ≤ M)
    {F G : Jet} (hf : F.Bound C) (hg : G.Bound C) (x : ℝ) (hx : 0 ≤ x) :
    |pairedTest q U F G x - pairedTest q U F G 0| ≤
      2*C*(1+(1/l)^2)*(3+2*M)*(1+x^2) := by
  let D := 2*C*(1+(1/l)^2)
  have hd : 0 < D := by unfold D; positivity
  have bound (J : Jet) (hj : J.Bound C) (y z : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      |J.val (out q y z) - J.val 0| ≤ D*(1+y^2) := by
    have h := (out_le (hl.trans_le hq) hy hz).trans (div_le_div_of_nonneg_left hy hl hq)
    have h0 := out_nonneg (hl.trans_le hq) hy hz
    refine (growth hc hj h0).trans ?_
    unfold D
    rw [mul_assoc (2*C)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h2 := pow_le_pow_left₀ h0 h 2
    rw [div_pow] at h2
    rw [div_pow, one_pow, add_mul, one_mul, mul_add, mul_one, div_mul_eq_mul_div, one_mul]
    linarith [sq_nonneg y, one_div_pos.mpr (pow_pos hl 2)]
  unfold pairedTest
  rw [← U.sub]
  refine (U.abs_le (g := fun u => D*(1+x^2) + (D*(1+u^2) + D*(1+u^2))) ?_).trans ?_
  · intro u hu'
    have h := bound F hf x u hx hu'
    have h' := bound G hg u x hu' hx
    have h'' := bound G hg u 0 hu' le_rfl
    rw [show out q 0 u = 0 by simp [out]]
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2,
      (abs_le.mp h').1, (abs_le.mp h').2, (abs_le.mp h'').1, (abs_le.mp h'').2])
  · simp only [FiniteLaw.add, FiniteLaw.mul, FiniteLaw.const]
    change D*(1+x^2) + (D*(1+_) + D*(1+_)) ≤ D*(3+2*M)*(1+x^2)
    nlinarith [mul_le_mul_of_nonneg_left hu hd.le, mul_nonneg
      (show 0 ≤ D*(3+2*M) - D by nlinarith) (sq_nonneg x)]

private lemma paired_eq (q : ℝ) (hq : 0 < q) (U S : FiniteLaw) (F G : Jet) :
    S.E (pairedTest q U F G) =
      (update q hq S U).E F.val - (update q hq U S).E G.val := by
  unfold pairedTest
  simp only [FiniteLaw.sub]
  rw [S.swap U (fun x u => G.val (out q u x))]
  rfl

/-- One interpolation point accounts for both orientations of the same list. -/
theorem one_list_change (d l M C : ℝ) (hd : 1 < d) (hl : 0 < l) (hM : 0 < M)
    (hC : 0 < C) :
    ∃ R : ℝ, 0 < R ∧ ∀ {n : ℕ} (L : ListParams n), L.d = d → L.v ≤ 1 →
      ∀ (q : ℝ) (hq : 0 < q), l ≤ q →
      ∀ (P U : FiniteLaw) (X : Fin n → ℝ) (hx : ∀ i, 0 ≤ X i),
      P.E (fun x => x^2) ≤ M → U.E (fun x => x^2) ≤ M →
      (empirical X L.pos hx).E (fun x => x^2) ≤ M →
      ∀ (F G : Jet), F.Bound C → G.Bound C →
      ∃ s : ℝ, ∃ hs : s ∈ Set.Icc (0:ℝ) 1,
        let X' := fun i => atom (X i) (hx i)
        let Y := empirical X L.pos hx
        let S := L.blend P X' s hs
        let A := L.list X'
        let A₀ := L.list (fun _ => P)
        |action (update q hq A U) (update q hq A₀ U) F -
          action (update q hq U A) (update q hq U A₀) G -
          action Y P (response L.d q L.hd hq S U F G)| ≤ R/n := by
  obtain ⟨R,hR,H⟩ := ListParams.blend_fresh d M (2*C*(1+(1/l)^2)*(3+2*M))
    hd hM (by positivity)
  refine ⟨R,hR,?_⟩
  intro n L he hv q hq hq' P U X hx hp hu hy F G hf hg
  obtain ⟨s,hs,e⟩ := H L he hv P X hx hp hy (pairedTest q U F G)
    (paired_growth hl hq' hM hC hu hf hg) (b := 1) ⟨zero_le_one,le_rfl⟩
  refine ⟨s,hs,?_⟩
  dsimp only at e ⊢
  rw [ListParams.blend_one, one_mul, paired_eq q hq, paired_eq q hq,
    sub_sub_sub_comm, mul_sub] at e
  unfold action
  simp only [show (response L.d q L.hd hq (L.blend P (fun i => atom (X i) (hx i)) s hs)
    U F G).val = fun t => L.d * (L.blend P (fun i => atom (X i) (hx i)) s hs).E
      (fun z => pairedTest q U F G (z+t/L.d)) from funext (response_val _ _ _ _ _ _ _ _), FiniteLaw.mul]
  exact e


private def offset (d : ℝ) (hd : 0 < d) (S : FiniteLaw) (J : Jet) : Jet where
  val x := S.E (fun a => J.val (a+x/d))
  slope x := S.E (fun a => J.slope (a+x/d)*(1/d))
  curv x := S.E (fun a => J.curv (a+x/d)*(1/d)*(1/d))
  first x hx := by
    apply S.hasDeriv (F := fun t a => J.val (a+t/d))
    intro a ha
    exact (J.first (a+x/d) (by positivity)).comp x ((hasDerivAt_id' x).div_const d |>.const_add a)
  second x hx := by
    apply S.hasDeriv (F := fun t a => J.slope (a+t/d)*(1/d))
    intro a ha
    exact ((J.second (a+x/d) (by positivity)).comp x
      ((hasDerivAt_id' x).div_const d |>.const_add a)).mul_const _

private lemma offset_bound {d B : ℝ} (hd : 1 < d) (hb : 0 < B) {S : FiniteLaw}
    (hs : S.E (fun a => a^2) ≤ B) {J : Jet} (hj : J.Bound 1) :
    (offset d (zero_lt_one.trans hd) S J).Bound (2+B) := by
  have hd0 := zero_lt_one.trans hd
  have shrink (z : ℝ) : |z*(1/d)| ≤ |z| := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hd0)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hd0).mpr hd.le)
  intro x hx
  constructor
  · refine (S.abs_le (f := fun a => J.slope (a+x/d)*(1/d))
      (g := fun a => (2+x)+a^2) ?_).trans ?_
    · intro a ha
      refine (shrink _).trans ((hj (a+x/d) (by positivity)).1.trans ?_)
      have h := div_le_self hx hd.le
      nlinarith [sq_nonneg (a-1)]
    · rw [S.add, S.const]
      nlinarith
  · refine (S.abs_le (f := fun a => J.curv (a+x/d)*(1/d)*(1/d))
      (g := fun _ => 1) ?_).trans ?_
    · intro a ha
      exact (shrink _).trans ((shrink _).trans (hj (a+x/d) (by positivity)).2)
    · rw [S.const]
      linarith

/-- Every interpolated list stays close to the reference list in smooth discrepancy. -/
theorem blend_disc (d M : ℝ) (hd : 1 < d) (hM : 0 < M) :
    ∃ R : ℝ, 0 < R ∧ ∀ {n : ℕ} (L : ListParams n), L.d = d → L.v ≤ 1 →
      ∀ (P : FiniteLaw) (X : Fin n → ℝ) (hx : ∀ i, 0 ≤ X i),
      P.E (fun x => x^2) ≤ M → (empirical X L.pos hx).E (fun x => x^2) ≤ M →
      ∀ (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1),
      disc (L.blend P (fun i => atom (X i) (hx i)) b hb) (L.list (fun _ => P)) ≤
        R*(disc (empirical X L.pos hx) P + 1/n) := by
  obtain ⟨B,hB,H⟩ := ListParams.blend_second_moment d M hd hM
  obtain ⟨R,hR,K⟩ := ListParams.blend_fresh d M (2*1) hd hM (by norm_num)
  have hd0 := zero_lt_one.trans hd
  refine ⟨R+d*(2+B), by positivity, ?_⟩
  intro n L he hv P X hx hp hy b hb
  apply disc_le
  intro J hj
  obtain ⟨s,hs,e⟩ := K L he hv P X hx hp hy J.val (fun _ => growth one_pos hj) hb
  let Y := empirical X L.pos hx
  let S := L.blend P (fun i => atom (X i) (hx i)) s hs
  let T := offset L.d L.hd S J
  have ht : T.Bound (2+B) := offset_bound (he.symm ▸ hd) hB (H L he hv P X hx hp hy s hs) hj
  have ha : |action Y P T| ≤ (2+B)*disc Y P := action_le (by positivity) ht
  have hD := disc_nonneg Y P
  have hterm : |b*L.d*action Y P T| ≤ d*((2+B)*disc Y P) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hb.1 L.hd.le)]
    exact mul_le_mul ((mul_le_of_le_one_left L.hd.le hb.2).trans_eq he) ha
      (abs_nonneg _) hd0.le
  let D := action (L.blend P (fun i => atom (X i) (hx i)) b hb) (L.list (fun _ => P)) J
  change |D - b*L.d*action Y P T| ≤ R/n at e
  change |D| ≤ (R+d*(2+B))*(disc Y P + 1/n)
  calc
    |D| ≤ R/n + d*((2+B)*disc Y P) := by
      simpa only [sub_add_cancel] using
        (abs_add_le (D - b*L.d*action Y P T) (b*L.d*action Y P T)).trans (add_le_add e hterm)
    _ ≤ _ := by
      rw [div_eq_mul_one_div R]
      nlinarith [mul_nonneg hR.le hD,
        mul_nonneg (show 0 ≤ d*(2+B) by positivity) (show 0 ≤ 1/(n:ℝ) by positivity)]

end SparseLaw.MessageLaw
