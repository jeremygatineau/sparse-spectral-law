module

public import SparseLaw.Slope.CornerRecurrence
public import SparseLaw.Slope.PayContinuity

@[expose] public section


/-! # A common interval for all moment orders -/
open MeasureTheory Set Real
open scoped NNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner
open Stationary Stationary.Tree PoissonLaw

structure Trial (d : ℝ≥0) (D : ℝ) where
  hd : 1 < (d:ℝ)
  upper : (d:ℝ) ≤ D
  q : Price
  small : (1-(q:ℝ))/(1-chi d) ≤ 1/(8*D)

def s (d : ℝ≥0) := 1-chi d

namespace Trial
variable {d : ℝ≥0} {D : ℝ} (T : Trial d D)
def w := (1-(T.q:ℝ))/s d

include T in
lemma dp : 0 < (d:ℝ) := zero_lt_one.trans T.hd
include T in
lemma Dp : 0 < D := T.dp.trans_le T.upper
lemma sp (hd : 1 < (d:ℝ)) : 0 < s d := sub_pos.mpr (chi_spec hd).1.2
lemma sl (hd : 1 < (d:ℝ)) : s d ≤ 1 := sub_le_self _ (chi_spec hd).1.1.le
lemma wp : 0 < T.w := div_pos (sub_pos.mpr T.q.2.2) (sp T.hd)
lemma qp : 0 < (T.q:ℝ) := T.q.2.1
lemma ql : (T.q:ℝ) ≤ 1 := T.q.2.2.le
lemma price : (T.q:ℝ) = 1-s d*T.w := by
  rw [w,mul_div_cancel₀ _ (sp T.hd).ne',sub_sub_cancel]

lemma roots (hd : 1 < (d:ℝ)) : (d:ℝ)-1 ≤ d*s d ∧ s d ≤ 2*((d:ℝ)-1) := by
  have h := chi_spec hd
  have e : s d = 1 - exp (-((d:ℝ)*s d)) := by
    unfold s
    rw [show -((d:ℝ)*(1-chi d)) = (d:ℝ)*(chi d-1) by ring,← h.2.1]
  have l := (Agenda.root_bounds (ε := (d:ℝ)-1) (sp hd) (by simpa using e)).2
  exact ⟨by linarith only [(Slightly.extinction_margin hd (sp hd) e).1],l⟩

lemma shift_bound : (d:ℝ)*(1-(T.q:ℝ)) ≤ s d/8 := by
  have h := T.Dp
  have i := (le_div_iff₀ (by positivity : 0 < 8*D)).mp
    (show T.w ≤ 1/(8*D) from T.small)
  rw [T.price,sub_sub_cancel]
  linarith only [mul_le_mul_of_nonneg_left i (sp T.hd).le,
    mul_le_mul_of_nonneg_right T.upper (mul_pos (sp T.hd) T.wp).le]

lemma half : (1:ℝ)/2 ≤ T.q := by
  linarith only [T.shift_bound,sl T.hd,le_mul_of_one_le_left
    (sub_nonneg.mpr T.ql) T.hd.le]

lemma gap : 1+s d/4 ≤ (d:ℝ)*(T.q:ℝ)^2 := by
  linarith only [T.shift_bound,(roots T.hd).2,
    mul_nonneg T.dp.le (sq_nonneg (1-(T.q:ℝ)))]

lemma high : 1/(d:ℝ) < T.q := by
  rw [div_lt_iff₀ T.dp,mul_comm]
  exact (lt_of_lt_of_le (by linarith [sp T.hd] : (1:ℝ) < 1+s d/4) T.gap).trans_le
    (mul_le_mul_of_nonneg_left (show (T.q:ℝ)^2 ≤ T.q by rw [sq]; exact mul_le_of_le_one_right T.qp.le T.ql) T.dp.le)

lemma power_gap (k : ℕ) (p : 1 ≤ k) :
    1/((d:ℝ)^k * (T.q:ℝ)^(k+1)) ≤ 1-s d/(4*D) := by
  have h := T.dp
  have m := T.qp
  have j := T.Dp
  have e := T.high
  rw [div_lt_iff₀ h,mul_comm] at e
  have a : (d:ℝ)*(T.q:ℝ)^2 ≤ (d:ℝ)^k * (T.q:ℝ)^(k+1) := by
    have b := pow_le_pow_right₀ e.le p
    rw [pow_one,mul_pow] at b
    rw [pow_succ (T.q:ℝ) k,← mul_assoc]
    simpa only [sq,mul_assoc] using mul_le_mul_of_nonneg_right b m.le
  have b : (d:ℝ)*(T.q:ℝ)^2 ≤ D :=
    (mul_le_of_le_one_right h.le (pow_le_one₀ m.le T.ql)).trans T.upper
  refine (one_div_le_one_div_of_le (by positivity) a).trans ?_
  rw [div_le_iff₀ (by positivity),sub_mul,one_mul]
  have r := mul_le_mul_of_nonneg_left b (div_nonneg (sp T.hd).le
    (by positivity : 0 ≤ 4*D))
  have t : s d/(4*D)*D = s d/4 := by field_simp
  linarith only [r,t,T.gap]

end Trial
end SparseLaw.Slope.Survival.Corner
