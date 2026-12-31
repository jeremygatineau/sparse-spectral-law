module

public import SparseLaw.Slope.CornerScalar

@[expose] public section


/-! # The gap of order s absorbs the squared response error -/
open MeasureTheory Set Real
open scoped NNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner
variable {d : ℝ≥0} {D M : ℝ} {T : Bool → Trial d D}

lemma cost_ge (m : 1 ≤ M) : 1 ≤ cost M := by unfold cost; nlinarith
lemma large_ge (m : 1 ≤ M) : 1 ≤ large M := by
  exact one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 80*M) (cost_ge m)

lemma delta_lip (b : Bounds T M) (l : z T*cost M ≤ 1/8) {a : ℝ}
    (t : |(T true).lambda-(T false).lambda| ≤ cost M*(a+B T+h T)) :
    B T ≤ 8*cost M*(h T+z T*a) := by
  have w := hp T
  have k := cost_ge b.one
  have y := bp T
  have e : ((T true).δ-(T false).δ)*(T false).lambda =
      ((T true).w-(T false).w) - (T true).δ*((T true).lambda-(T false).lambda) := by
    rw [(T true).balance,(T false).balance]
    ring
  have j : B T*(1/2) ≤ h T + 2*z T*(cost M*(a+B T+h T)) := by
    apply (mul_le_mul_of_nonneg_left (b.low false) y).trans
    rw [B,← abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans (b.low false)),← abs_mul,e]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (T true).dpow]
    exact add_le_add le_rfl (mul_le_mul (b.size true) t (abs_nonneg _)
      ((T true).dpow.le.trans (b.size true)))
  linarith only [j,mul_le_mul_of_nonneg_right l y,mul_le_mul_of_nonneg_right l w,
    le_mul_of_one_le_left w k,w]

lemma squared_gap (T : Bool → Trial d D) : s d/4 ≤ (d:ℝ)-(lead T)^2 := by
  have h := (T true).gap
  have p := (T true).qp
  have l := pow_le_one₀ p.le (T true).ql (n := 2)
  rw [lead,inv_pow,le_sub_comm,inv_le_iff_one_le_mul₀ (pow_pos p 2)]
  linarith only [h,mul_le_of_le_one_right (Trial.sp (T true).hd).le l]

lemma absorb_energy {s a x q e r d : ℝ} (p : 0 < s) (l : s ≤ 1)
    (ap : 0 ≤ a) (qp : 0 ≤ q) (q2 : q ≤ 2) (g : s/4 ≤ d-q^2)
    (w : 0 ≤ x) (v : 0 ≤ e) (small : r ≤ 1/128)
    (t : d*a^2 ≤ (1-s)*(q*a+s*x)^2 + s*(q*a+e)^2)
    (u : x ≤ e) (i : e ≤ x + r*a) : a ≤ 128*x := by
  by_contra! fail
  have h : 0 < a := lt_of_le_of_lt (by positivity) fail
  have b : e ≤ a/64 := by linarith only [i,mul_le_mul_of_nonneg_right small ap,fail]
  have c : (q*a+s*x)^2 ≤ (q*a)^2 + s*(2*(q*a)*e + e^2) := by
    have j : x^2 ≤ e^2 := pow_le_pow_left₀ w u _
    linarith only [mul_le_mul_of_nonneg_left u (mul_nonneg p.le (mul_nonneg qp ap)),
      mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (sq_nonneg x) l).trans j) p.le]
  have n := mul_nonneg p.le (add_nonneg (mul_nonneg (mul_nonneg two_pos.le
    (mul_nonneg qp ap)) v) (sq_nonneg e))
  have y : d*a^2 ≤ (q*a)^2 + 2*s*(2*(q*a)*e+e^2) := by
    linarith only [t,mul_le_mul_of_nonneg_left c (sub_nonneg.mpr l),
      mul_nonneg p.le n]
  have j : 2*(q*a)*e+e^2 ≤ 4*a*(a/64)+(a/64)^2 := by
    apply add_le_add _ (pow_le_pow_left₀ v b _)
    exact mul_le_mul (by linarith only [mul_le_mul_of_nonneg_right q2 ap]) b v (by positivity)
  linarith only [y,mul_le_mul_of_nonneg_right g (sq_nonneg a),
    mul_le_mul_of_nonneg_left j p.le,mul_pos p (pow_pos h 2)]

end SparseLaw.Slope.Survival.Corner
