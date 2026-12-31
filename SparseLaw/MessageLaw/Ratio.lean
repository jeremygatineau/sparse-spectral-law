module

public import SparseLaw.MessageLaw.Rounded
public import SparseLaw.Flow.Unordered
public import SparseLaw.MessageLaw.ReferenceTests
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Comparison across prices and positive regularizers on the same tree -/

noncomputable section
namespace SparseLaw.MessageLaw
open MeasureTheory Stationary Stationary.Tree Filter Topology
open scoped NNReal

variable {d : ℝ≥0} {q v w a M : ℝ} {n : ℕ}

/-- Slack in the comparison of the widths pays for a change of price.
In the direction from $(q,v)$ to $(t,w)$ the extra term in the opposite
input is `a*v-w`, multiplied by an incoming sum of at least `w`. -/
private lemma iter_compare {t : ℝ} (hd : 0 < (d : ℝ)) (hq : 0 < q) (ht : 0 < t)
    (hv : 0 < v) (hw : 0 < w) (hvw : v ≤ a*w) (hwv : w ≤ a*v)
    (qt : t-q ≤ (a*v-w)*w) (tq : q-t ≤ (a*w-v)*v) (n : ℕ) (s : Bool) (z : Env) :
    iter offspring d q v n s z ≤ a * iter offspring d t w n s z := by
  induction n generalizing q t v w s z with
  | zero =>
    cases s
    · simp [iter]
    · simp only [iter, ite_true, ← mul_div_assoc, mul_one]
      rwa [div_le_div_iff₀ hv hw, one_mul]
  | succ n ih =>
    have b {q t v w : ℝ} (qp : 0 < q) (tp : 0 < t) (vp : 0 < v) (wp : 0 < w)
        (vw : v ≤ a*w) (wv : w ≤ a*v) (h : t-q ≤ (a*v-w)*w) (g : q-t ≤ (a*w-v)*v)
        (r c : Bool) :
        branchInput offspring d v c (iter offspring d q v n r) z + (a*w-v) ≤
          a * branchInput offspring d w c (iter offspring d t w n r) z := by
      unfold branchInput LogRatio.Tree.avg
      rw [add_right_comm, add_sub_cancel, mul_add, ← mul_div_assoc, Finset.mul_sum]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun _ _ => ih qp tp vp wp vw wv h g r _) hd.le)
    have lower {p u : ℝ} (hp : 0 < p) (hu : 0 < u) (i c : Bool) :
        u ≤ branchInput offspring d u c (iter offspring d p u n i) z :=
      le_branchInput hd (iter_bounds hd hp hu n i).1 c z
    have U := hv.trans_le (lower hq hv (!s) false)
    have V := hv.trans_le (lower hq hv s true)
    have U' := hw.trans_le (lower ht hw (!s) false)
    have low := lower ht hw s true
    have V' := hw.trans_le low
    have cost := qt.trans (mul_le_mul_of_nonneg_left low (sub_nonneg.mpr hwv))
    simp only [iter, step, message]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right
      (b ht hq hw hv hwv hvw tq qt (!s) false) (mul_pos V V').le,
      mul_le_mul_of_nonneg_left (b hq ht hv hw hvw hwv qt tq s true) hq.le,
      mul_le_mul_of_nonneg_left cost V.le, mul_nonneg hq.le (sub_nonneg.mpr hvw)]

theorem stationary_compare {t : ℝ} (hd : 0 < (d : ℝ)) (hq : 0 < q) (ht : 0 < t)
    (hv : 0 < v) (hw : 0 < w) (hvw : v ≤ a*w) (hwv : w ≤ a*v)
    (qt : t-q ≤ (a*v-w)*w) (tq : q-t ≤ (a*w-v)*v) :
    ∀ᵐ z ∂poisson d, stationary d q v z ≤ a * stationary d t w z ∧
      stationary d t w z ≤ a * stationary d q v z := by
  filter_upwards [Flow.stationary_limit hd hq hv, Flow.stationary_limit hd ht hw] with z l r
  exact ⟨le_of_tendsto_of_tendsto l (r.const_mul a)
    (.of_forall fun n => iter_compare hd hq ht hv hw hvw hwv qt tq n false z),
    le_of_tendsto_of_tendsto r (l.const_mul a)
    (.of_forall fun n => iter_compare hd ht hq hw hv hwv hvw tq qt n false z)⟩

theorem stationary_ratio (hd : 0 < (d : ℝ)) (hq : 0 < q) (hv : 0 < v) (hw : 0 < w)
    (hvw : v ≤ a*w) (hwv : w ≤ a*v) :
    ∀ᵐ z ∂poisson d, stationary d q v z ≤ a * stationary d q w z ∧
      stationary d q w z ≤ a * stationary d q v z :=
  stationary_compare hd hq hq hv hw hvw hwv
    (by rw [sub_self]; exact mul_nonneg (sub_nonneg.mpr hwv) hw.le)
    (by rw [sub_self]; exact mul_nonneg (sub_nonneg.mpr hvw) hv.le)

private lemma rounded_integrable (hd : 0 < (d : ℝ)) (hq : 0 < q) (hv : 0 < v)
    (R : Rounded d q v n) (f : ℝ → ℝ) :
    Integrable (fun z => f (R.r (stationary d q v z))) (poisson d) := by
  obtain ⟨B, hB⟩ := (R.finite.image (fun x => ‖f x‖)).bddAbove
  exact (integrable_const B).mono'
    ((measurable_test R.meas R.finite f).comp (stationary_spec hd hq hv).1).aestronglyMeasurable
    (.of_forall fun z => hB ⟨_, Set.mem_range_self _, rfl⟩)

private lemma rounded_test {x y δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 1 ≤ a) (hb : a ≤ 2) (hδ : 0 ≤ δ)
    (hxy : x ≤ a*(y+δ)) (hyx : y ≤ a*(x+δ)) {J : Jet} (h : J.Bound 1) :
    |J.val x - J.val y| ≤ 6*(a-1+δ)*(1+x^2+y^2) := by
  have diff : |x-y| ≤ (a-1+δ)*(2+x+y) := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr ha) hx,
      mul_nonneg (sub_nonneg.mpr ha) hy, mul_le_mul_of_nonneg_right hb hδ]
  have lip := Reference.center_lip h hx hy
  simp only [Reference.center, max_eq_left hx, max_eq_left hy, sub_sub_sub_cancel_right] at lip
  refine lip.trans ((mul_le_mul_of_nonneg_left diff (by positivity)).trans ?_)
  have h0 : 0 ≤ a-1+δ := by linarith
  have b : (1+x+y)*(2+x+y) ≤ 6*(1+x^2+y^2) := by
    nlinarith [sq_nonneg (x-y), sq_nonneg (x-1), sq_nonneg (y-1)]
  linarith only [mul_le_mul_of_nonneg_left b h0]

/-- Uniform comparison with no restriction on proximity to the spectral edge. -/
theorem rounded_compare {t : ℝ} (hd : 1 < (d : ℝ)) (hq : 0 < q) (ht : 0 < t) (hv : 0 < v) (hw : 0 < w)
    (ha : 1 ≤ a) (hb : a ≤ 2) (hvw : v ≤ a*w) (hwv : w ≤ a*v)
    (qt : t-q ≤ (a*v-w)*w) (tq : q-t ≤ (a*w-v)*v)
    (R : Rounded d q v n) (T : Rounded d t w n)
    (mv : (∫ z, stationary d q v z ^ 2 ∂poisson d) ≤ M)
    (mw : (∫ z, stationary d t w z ^ 2 ∂poisson d) ≤ M) (hn : 0 < n) :
    disc R.P T.P ≤ 12*(1+M)*(a-1+1/(n:ℝ)) := by
  have dp := zero_lt_one.trans hd
  have ap := zero_le_one.trans ha
  have c : 0 ≤ a-1+1/(n:ℝ) := add_nonneg (sub_nonneg.mpr ha) (by positivity)
  apply disc_le
  intro J h
  have ix := rounded_integrable dp hq hv R (fun x => x^2)
  have iy := rounded_integrable dp ht hw T (fun x => x^2)
  unfold action
  rw [← R.eval, ← T.eval, ← integral_sub (rounded_integrable dp hq hv R J.val)
    (rounded_integrable dp ht hw T J.val), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (((integrable_const (1:ℝ)).add ix).add iy |>.const_mul (6*(a-1+1/(n:ℝ)))) ?_).trans ?_
  · filter_upwards [stationary_compare dp hq ht hv hw hvw hwv qt tq, R.error, T.error] with z e r t
    rw [Real.norm_eq_abs]
    exact rounded_test (R.nn _) (T.nn _) ha hb (by positivity)
      (r.1.trans (e.1.trans (mul_le_mul_of_nonneg_left t.2 ap)))
      (t.1.trans (e.2.trans (mul_le_mul_of_nonneg_left r.2 ap))) h
  · rw [integral_const_mul, integral_add' ((integrable_const (1:ℝ)).add ix) iy,
      integral_add' (integrable_const (1:ℝ)) ix, integral_const, probReal_univ, one_smul,
      R.eval (fun x => x^2), T.eval (fun x => x^2)]
    have b := add_le_add ((R.moment 2).trans mv) ((T.moment 2).trans mw)
    linarith only [mul_le_mul_of_nonneg_right b c, c]

/-- Uniform comparison with no restriction on proximity to the spectral edge. -/
theorem rounded_ratio (hd : 1 < (d : ℝ)) (hq : 0 < q) (hv : 0 < v) (hw : 0 < w)
    (ha : 1 ≤ a) (hb : a ≤ 2) (hvw : v ≤ a*w) (hwv : w ≤ a*v)
    (R : Rounded d q v n) (T : Rounded d q w n)
    (mv : (∫ z, stationary d q v z ^ 2 ∂poisson d) ≤ M)
    (mw : (∫ z, stationary d q w z ^ 2 ∂poisson d) ≤ M) (hn : 0 < n) :
    disc R.P T.P ≤ 12*(1+M)*(a-1+1/(n:ℝ)) :=
  rounded_compare hd hq hq hv hw ha hb hvw hwv
    (by rw [sub_self]; exact mul_nonneg (sub_nonneg.mpr hwv) hw.le)
    (by rw [sub_self]; exact mul_nonneg (sub_nonneg.mpr hvw) hv.le) R T mv mw hn

theorem rounded_price {t : ℝ} (hd : 1 < (d : ℝ)) (hq : 0 < q) (ht : 0 < t) (hv : 0 < v)
    (ha : 1 ≤ a) (hb : a ≤ 2) (h : |q-t| ≤ (a-1)*v^2)
    (R : Rounded d q v n) (T : Rounded d t v n)
    (mv : (∫ z, stationary d q v z ^ 2 ∂poisson d) ≤ M)
    (mw : (∫ z, stationary d t v z ^ 2 ∂poisson d) ≤ M) (hn : 0 < n) :
    disc R.P T.P ≤ 12*(1+M)*(a-1+1/(n:ℝ)) := by
  have e := le_mul_of_one_le_left hv.le ha
  obtain ⟨b,c⟩ := abs_le.mp h
  exact rounded_compare hd hq ht hv hv ha hb e e (by linarith only [b])
    (by linarith only [c]) R T mv mw hn

end SparseLaw.MessageLaw
