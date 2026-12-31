module

public import SparseLaw.MessageLaw.Kernel
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section


/-! # Response of a pair of tests to one inserted message -/

noncomputable section
namespace SparseLaw.MessageLaw

variable {d q s u t : ℝ}

private lemma kernel_derivs (hd : 0 < d) (hq : 0 < q) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (ht : 0 ≤ t) :
    HasDerivAt (A d q s u) (a d q s u t) t ∧
    HasDerivAt (B d q s u) (-b d q s u t) t ∧
    HasDerivAt (a d q s u) (-(2/d) * a d q s u t * B d q s u t) t ∧
    HasDerivAt (b d q s u) (-(2/d) * b d q s u t * B d q s u t) t := by
  have hi := ((hasDerivAt_id' t).div_const d).const_add s
  have hD := (hi.const_mul u).const_add q
  have hE := (hi.mul_const u).const_add q
  have h₁ : 0 < q + u*(s+t/d) := by positivity
  have h₂ : 0 < q + (s+t/d)*u := by positivity
  have hB : HasDerivAt (B d q s u) (-b d q s u t) t := by
    convert (hasDerivAt_const t u).div hE h₂.ne' using 1
    · rfl
    unfold b B out
    field_simp
    ring
  refine ⟨?_, hB, ?_, ?_⟩
  · convert hi.div hD h₁.ne' using 1
    · rfl
    unfold a
    field_simp
    ring
  · convert (hasDerivAt_const t q).div ((hD.pow 2).const_mul d)
      (mul_pos hd (pow_pos h₁ 2)).ne' using 1
    · rfl
    unfold a B out
    rw [mul_comm (s+t/d) u]
    norm_num
    field_simp
  · convert (hB.pow 2).div_const d using 1
    · rfl
    norm_num
    ring

def secondTerm (d q s u t : ℝ) (F G : Jet) :=
  (a d q s u t ^ 2 * F.curv (A d q s u t) - b d q s u t ^ 2 * G.curv (B d q s u t)) -
  2/d * (a d q s u t * B d q s u t * F.slope (A d q s u t) +
         b d q s u t * B d q s u t * G.slope (B d q s u t))

/-- Opposite signs of the two tests give positive coefficients in the slope. -/
def response (d q : ℝ) (hd : 0 < d) (hq : 0 < q) (S U : FiniteLaw) (F G : Jet) : Jet where
  val t := d * S.E (fun s => U.E (fun u => F.val (A d q s u t) - G.val (B d q s u t)))
  slope := K d q S U F.slope G.slope
  curv t := d * S.E (fun s => U.E (fun u => secondTerm d q s u t F G))
  first t ht := by
    unfold K
    apply HasDerivAt.const_mul
    apply S.hasDeriv
    intro s hs
    apply U.hasDeriv
    intro u hu
    obtain ⟨hA,hB,_⟩ := kernel_derivs hd hq hs hu ht
    convert ((F.first _ (A_nonneg hd hq hs hu ht)).comp t hA).sub
      ((G.first _ (B_nonneg hd hq hs hu ht)).comp t hB) using 1
    · rfl
    · ring
  second t ht := by
    unfold K
    apply HasDerivAt.const_mul
    apply S.hasDeriv
    intro s hs
    apply U.hasDeriv
    intro u hu
    obtain ⟨hA,hB,ha,hb⟩ := kernel_derivs hd hq hs hu ht
    convert (ha.mul ((F.second _ (A_nonneg hd hq hs hu ht)).comp t hA)).add
      (hb.mul ((G.second _ (B_nonneg hd hq hs hu ht)).comp t hB)) using 1
    · rfl
    · simp only [Function.comp_apply, secondTerm]
      ring

lemma response_val (d q : ℝ) (hd : 0 < d) (hq : 0 < q) (S U : FiniteLaw) (F G : Jet)
    (t : ℝ) : (response d q hd hq S U F G).val t =
      d * S.E (fun s => U.E (fun u => F.val (A d q s u t) - G.val (B d q s u t))) := rfl

lemma response_slope (d q : ℝ) (hd : 0 < d) (hq : 0 < q) (S U : FiniteLaw) (F G : Jet)
    (t : ℝ) : (response d q hd hq S U F G).slope t = K d q S U F.slope G.slope t := rfl

variable {l M C : ℝ}

private lemma product_bound (hd : 0 < d) (hq : 0 < q) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (ht : 0 ≤ t) : B d q s u t * A d q s u t ≤ 1/q := by
  unfold B A out
  rw [mul_comm (s+t/d) u, div_mul_div_comm, div_le_div_iff₀ (by positivity) hq]
  have h : 0 ≤ u * (s+t/d) := by positivity
  nlinarith only [sq_nonneg q, sq_nonneg (u * (s+t/d)), mul_nonneg h hq.le]

private lemma small_pow (hu : 0 ≤ u) (n : ℕ) (hn : n ≤ 4) : u^n ≤ 1 + u^4 := by
  rcases le_total u 1 with h|h
  · exact (pow_le_one₀ hu h).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ h hn).trans (le_add_of_nonneg_left zero_le_one)

private def cost (d L C : ℝ) := 2/d * C * (2*L^2 + L^3 + L^4)

private lemma slope_cost (hd : 1 < d) (hl : 0 < l) (hq : l ≤ q) (hs : 0 ≤ s)
    (hu : 0 ≤ u) (ht : 0 ≤ t) (hC : 0 < C) {f g : ℝ}
    (hf : |f| ≤ C*(1+A d q s u t)) (hg : |g| ≤ C*(1+B d q s u t)) :
    |2/d * (a d q s u t * B d q s u t * f + b d q s u t * B d q s u t * g)| ≤
      cost d (1/l) C * (1+u^4) := by
  have hd' := zero_lt_one.trans hd
  have hq' := hl.trans_le hq
  let L := 1/l
  have hL : 0 < L := by unfold L; positivity
  have hA := A_nonneg hd' hq' hs hu ht
  have hB := B_nonneg hd' hq' hs hu ht
  have ha := a_nonneg hd' hq' s u t
  have hb := b_nonneg hd' q s u t
  have haL : a d q s u t ≤ L := (a_le hd' hq' hs hu ht).trans
    (one_div_le_one_div_of_le hl (hq.trans (le_mul_of_one_le_left hq'.le hd.le)))
  have hBL : B d q s u t ≤ L*u := by
    rw [show L*u = u/l by unfold L; ring]
    exact (B_le hd' hq' hs hu ht).trans (div_le_div_of_nonneg_left hu hl hq)
  have hBA : B d q s u t * A d q s u t ≤ L :=
    (product_bound hd' hq' hs hu ht).trans (one_div_le_one_div_of_le hl hq)
  have hbB : b d q s u t ≤ B d q s u t ^ 2 := div_le_self (sq_nonneg _) hd.le
  have h₁ : |a d q s u t * B d q s u t * f| ≤ C * (2*L^2*(1+u^4)) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg ha hB)]
    calc
      _ ≤ a d q s u t * B d q s u t * (C*(1+A d q s u t)) := by gcongr
      _ = C * (a d q s u t * (B d q s u t + B d q s u t * A d q s u t)) := by ring
      _ ≤ C * (L * (L*u + L)) := by gcongr
      _ = C * L^2 * (u+1) := by ring
      _ ≤ C * L^2 * (2*(1+u^4)) := by
        gcongr
        linarith [small_pow hu 1 (by decide), pow_nonneg hu 4]
      _ = _ := by ring
  have h₂ : |b d q s u t * B d q s u t * g| ≤ C * ((L^3+L^4)*(1+u^4)) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hb hB)]
    calc
      _ ≤ B d q s u t ^ 2 * B d q s u t * (C*(1+B d q s u t)) := by gcongr
      _ = C * (B d q s u t ^ 3 + B d q s u t ^ 4) := by ring
      _ ≤ C * ((L*u)^3 + (L*u)^4) := by gcongr
      _ = C * (L^3*u^3 + L^4*u^4) := by ring
      _ ≤ C * (L^3*(1+u^4) + L^4*(1+u^4)) := by
        have := small_pow hu 3 (by decide)
        gcongr
        linarith
      _ = _ := by ring
  rw [abs_mul, abs_of_pos (show 0 < 2/d by positivity)]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    (show 0 ≤ 2/d by positivity)).trans_eq ?_
  unfold cost L
  ring

private lemma avg_bound (P : FiniteLaw) (f g r : ℝ → ℝ) {R : ℝ}
    (h : ∀ x, 0 ≤ x → |f x| ≤ g x + r x) (hr : P.E r ≤ R) :
    |P.E f| ≤ P.E g + R := by
  refine (P.abs_le (g := fun x => g x + r x) h).trans ?_
  rw [P.add]
  exact add_le_add le_rfl hr

/-- The cost of differentiating the kernel coefficients is uniform in the
first law and requires only the fourth moment of the second law. -/
theorem response_curv (hd : 1 < d) (hl : 0 < l) (hM : 0 < M) (hC : 0 < C) :
    ∃ R : ℝ, 0 < R ∧ ∀ (q : ℝ) (hq : l ≤ q) (S U : FiniteLaw),
      U.E (fun x => x^4) ≤ M → ∀ (t : ℝ), 0 ≤ t → ∀ (F G : Jet) (w : ℝ → ℝ),
      F.Controls (fun x => C*(1+x)) w → G.Controls (fun x => C*(1+x)) w →
      |(response d q (zero_lt_one.trans hd) (hl.trans_le hq) S U F G).curv t| ≤
        K₂ d q S U w t + R := by
  have hd' := zero_lt_one.trans hd
  let c := cost d (1/l) C
  have hc : 0 < c := by unfold c cost; positivity
  refine ⟨d * (c * (1+M)), by positivity, ?_⟩
  intro q hq S U hm t ht F G w hF hG
  have hq' := hl.trans_le hq
  unfold response K₂
  dsimp only
  rw [abs_mul, abs_of_pos hd', ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hd'.le
  refine avg_bound S _ _ (fun _ => c * (1+M)) ?_ (S.const _).le
  intro s hs
  refine avg_bound U _ _ (fun u => c * (1+u^4)) ?_ ?_
  · intro u hu
    obtain ⟨hf,hf'⟩ := hF _ (A_nonneg hd' hq' hs hu ht)
    obtain ⟨hg,hg'⟩ := hG _ (B_nonneg hd' hq' hs hu ht)
    unfold secondTerm
    refine (abs_sub _ _).trans (add_le_add ?_ (slope_cost hd hl hq hs hu ht hC hf hg))
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (a d q s u t)),
      abs_of_nonneg (sq_nonneg (b d q s u t))]
    exact add_le_add (mul_le_mul_of_nonneg_left hf' (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hg' (sq_nonneg _))
  · rw [U.mul, U.add, U.const]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hm) hc.le

end SparseLaw.MessageLaw
