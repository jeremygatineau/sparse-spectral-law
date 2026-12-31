module

public import SparseLaw.MessageLaw.Distance
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section


/-! # Passing from smooth discrepancy to locally Lipschitz tests -/

noncomputable section
namespace SparseLaw.MessageLaw

private def forward (h : ℝ) (F : ℝ → ℝ) (x : ℝ) := (F (x+h) - F x) / h

private lemma forward_deriv {F G : ℝ → ℝ} (d : ∀ x, HasDerivAt F (G x) x)
    (h x : ℝ) : HasDerivAt (forward h F) (forward h G x) x := by
  have shift : HasDerivAt (fun t => F (t+h)) (G (x+h)) x := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (d (x+h)).comp x ((hasDerivAt_id x).add_const h)
  exact (shift.sub (d x)).div_const h

private lemma forward_value {F G : ℝ → ℝ} (d : ∀ x, HasDerivAt F (G x) x)
    {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ∃ y ∈ Set.Ioo x (x+h), G y = forward h F x := by
  obtain ⟨y, hy, e⟩ := exists_hasDerivAt_eq_slope F G (lt_add_of_pos_right x hh)
    (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => d t)
  exact ⟨y, hy, by simpa [forward] using e⟩

private lemma forward_bound {g : ℝ → ℝ} {B h : ℝ} (hh : 0 < h)
    (hb : ∀ x, |g x| ≤ B) (x : ℝ) : |forward h g x| ≤ (B+B)/h := by
  rw [forward, abs_div, abs_of_pos hh]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hb _) (hb _))) hh.le

private lemma primitive {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ G : ℝ → ℝ, ∀ x, HasDerivAt G (g x) x :=
  ⟨fun t => ∫ x in (0 : ℝ)..t, g x, fun _ =>
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt⟩

private lemma compare_tests {P Q : FiniteLaw} {f g : ℝ → ℝ} {ε : ℝ}
    (hp : |P.E f - P.E g| ≤ ε/4) (hq : |Q.E f - Q.E g| ≤ ε/4)
    (hg : |P.E g - Q.E g| ≤ ε/2) : |P.E f - Q.E f| ≤ ε := by
  rw [abs_sub_comm (Q.E f)] at hq
  refine (abs_sub_le _ (P.E g) _).trans ?_
  exact (add_le_add hp ((abs_sub_le _ (Q.E g) _).trans (add_le_add hg hq))).trans
    (by linarith)

/-- Uniform comparison for bounded Lipschitz tests on the half-line. -/
theorem bounded_lipschitz_test {B L ε : ℝ} (hB : 0 < B) (hL : 0 < L) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P Q : FiniteLaw, disc P Q ≤ δ →
      ∀ f : ℝ → ℝ, (∀ x, 0 ≤ x → |f x| ≤ B) →
        (∀ x y, 0 ≤ x → 0 ≤ y → |f x - f y| ≤ L * |x-y|) →
        |P.E f - Q.E f| ≤ ε := by
  let h := ε / (8*L)
  have hh : 0 < h := by unfold h; positivity
  let A := (B+B)/h
  let C := A + (A+A)/h
  have ha : 0 < A := by unfold A; positivity
  have hc : 0 < C := by unfold C; positivity
  refine ⟨(ε/2)/C, by positivity, ?_⟩
  intro P Q hd f hb hl
  let g := fun x : ℝ => f (max x 0)
  have bg : ∀ x, |g x| ≤ B := fun x => hb _ (le_max_right x 0)
  have lg : LipschitzWith (Real.toNNReal L) g := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL.le]
    exact (hl _ _ (le_max_right x 0) (le_max_right y 0)).trans
      (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs x y 0) hL.le)
  obtain ⟨G, dG⟩ := primitive lg.continuous
  obtain ⟨F, dF⟩ := primitive (continuous_iff_continuousAt.mpr fun x => (dG x).continuousAt)
  let J : Jet := ⟨forward h (forward h F), forward h (forward h G), forward h (forward h g),
    fun x _ => forward_deriv (forward_deriv dF h) h x,
    fun x _ => forward_deriv (forward_deriv dG h) h x⟩
  have bj : J.Bound C := by
    intro x hx
    constructor
    · change |forward h (forward h G) x| ≤ _
      obtain ⟨y, _, e⟩ := forward_value (forward_deriv dG h) hh x
      rw [← e]
      exact (forward_bound hh bg y).trans ((show A ≤ C by unfold C; exact le_add_of_nonneg_right (by positivity)).trans
        (le_mul_of_one_le_right hc.le (by linarith)))
    · exact (forward_bound hh (forward_bound hh bg) x).trans (le_add_of_nonneg_left ha.le)
  have approx (S : FiniteLaw) : |S.E f - S.E J.val| ≤ ε/4 := by
    rw [← S.sub]
    refine (S.abs_le (g := fun _ => ε/4) ?_).trans_eq (S.const _)
    intro x hx
    obtain ⟨y, ⟨xy, yh⟩, ey⟩ := forward_value (forward_deriv dF h) hh x
    obtain ⟨z, ⟨yz, zh⟩, ez⟩ := forward_value dG hh y
    have xz := xy.trans yz
    have zj : f z = J.val x := by
      simpa only [g, max_eq_left (hx.trans xz.le)] using ez.trans ey
    rw [← zj]
    refine (hl x z hx (hx.trans xz.le)).trans ?_
    rw [abs_of_neg (sub_neg.mpr xz)]
    calc
      _ ≤ L * (2*h) := mul_le_mul_of_nonneg_left (by linarith) hL.le
      _ = ε/4 := by unfold h; field_simp; ring
  apply compare_tests (approx P) (approx Q)
  exact (action_le hc bj).trans (by rw [mul_comm]; exact (le_div_iff₀ hc).mp hd)

private lemma clip_error {B R : ℝ} (hB : 0 < B) (hr : 1 ≤ R)
    {f : ℝ → ℝ} (hb : ∀ x, 0 ≤ x → |f x| ≤ B*(1+x^2)) (x : ℝ) (hx : 0 ≤ x) :
    |f x - f (min x R)| ≤ (4*B/R) * x^4 := by
  have rp : 0 < R := by linarith
  rcases le_total x R with h | h
  · rw [min_eq_left h, sub_self, abs_zero]
    positivity
  rw [min_eq_right h]
  have h1 : 1 ≤ x^2 := one_le_pow₀ (hr.trans h)
  have h2 : R^2 ≤ x^2 := by gcongr
  calc
    _ ≤ B*(1+x^2) + B*(1+R^2) :=
      (abs_sub _ _).trans (add_le_add (hb x hx) (hb R rp.le))
    _ ≤ 4*B*x^2 := by
      rw [← mul_add, show 4*B*x^2 = B*(4*x^2) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) hB.le
    _ ≤ (4*B/R) * x^4 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ rp, mul_assoc (4*B)]
      gcongr
      nlinarith [mul_le_mul_of_nonneg_left (show R ≤ x^2 by nlinarith) (sq_nonneg x)]

/-- A fourth moment bound allows the Lipschitz hypothesis to be restricted to
a compact interval chosen before the Lipschitz constant. -/
theorem weak_test {B M ε : ℝ} (hB : 0 < B) (hM : 0 < M) (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ L : ℝ, 0 < L → ∃ δ : ℝ, 0 < δ ∧ ∀ P Q : FiniteLaw,
      P.E (fun x => x^4) ≤ M → Q.E (fun x => x^4) ≤ M → disc P Q ≤ δ →
      ∀ f : ℝ → ℝ, (∀ x, 0 ≤ x → |f x| ≤ B*(1+x^2)) →
        (∀ x y, x ∈ Set.Icc 0 R → y ∈ Set.Icc 0 R → |f x-f y| ≤ L*|x-y|) →
        |P.E f-Q.E f| ≤ ε := by
  let R := max 1 (16*B*M/ε)
  have hr : 1 ≤ R := le_max_left _ _
  have rp : 0 < R := lt_of_lt_of_le (div_pos (mul_pos (by positivity) hM) hε) (le_max_right _ _)
  refine ⟨R, hr, ?_⟩
  intro L hL
  obtain ⟨δ, hδ, test⟩ := bounded_lipschitz_test (B := B*(1+R^2)) (by positivity)
    hL (half_pos hε)
  refine ⟨δ, hδ, ?_⟩
  intro P Q hp hq hd f hb hl
  let g := fun x => f (min x R)
  have err (S : FiniteLaw) (hs : S.E (fun x => x^4) ≤ M) : |S.E f - S.E g| ≤ ε/4 := by
    rw [← S.sub]
    refine (S.abs_le (clip_error hB hr hb)).trans ?_
    rw [S.mul]
    refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ rp]
    linarith [(div_le_iff₀ hε).mp (show 16*B*M/ε ≤ R from le_max_right _ _)]
  have mem (x : ℝ) (hx : 0 ≤ x) : min x R ∈ Set.Icc 0 R :=
    ⟨le_min hx rp.le, min_le_right _ _⟩
  apply compare_tests (err P hp) (err Q hq)
  apply test P Q hd g
  · intro x hx
    refine (hb _ (mem x hx).1).trans ?_
    gcongr
    exact min_le_right _ _
  · intro x y hx hy
    refine (hl _ _ (mem x hx) (mem y hy)).trans (mul_le_mul_of_nonneg_left ?_ hL.le)
    simpa [Real.dist_eq] using (LipschitzWith.id.min_const R).dist_le_mul x y

end SparseLaw.MessageLaw
