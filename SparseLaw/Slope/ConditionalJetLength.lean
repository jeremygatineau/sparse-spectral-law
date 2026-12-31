module

public import SparseLaw.Slope.ConditionalJetGainLp

@[expose] public section


/-! # The geometric length multiplier in the normalization of the messages -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet.Parameters
open Stationary.Tree
variable (P : Parameters) (p : ℝ≥0∞) [Fact (1 ≤ p)] {D x : ℝ}

/-- C=(dq)⁻ᴿ. The direct child sum uses c=C/(dq). -/
def multiplier (x : ℝ) := (P.d*(1-P.s*x)) • P.lpJet p 0 x

lemma multiplier_smooth (cap : P.d ≤ D) (n : ℕ) :
    ContDiffOn ℝ n (P.multiplier p) (widths D) := by
  exact (show ContDiffOn ℝ n (fun v => P.d*(1-P.s*v)) (widths D) by fun_prop).smul
    (P.lpJet_smooth p cap 0 n)

omit [Fact (1 ≤ p)] in
lemma multiplier_ae (cap : P.d ≤ D) (hx : x ∈ widths D) :
    P.multiplier p x =ᵐ[P.env] fun w => ((P.d*(1-P.s*x))⁻¹)^((w 0).2.2) := by
  have v := (purePower_bound P.hd cap P.hs P.eq hx (le_refl 2)).1
  have t : 0 < P.d*(1-P.s*x) := by linarith only [v,P.hd]
  filter_upwards [Lp.coeFn_smul (P.d*(1-P.s*x)) (P.lpJet p 0 x),P.lpJet_ae p cap hx 0]
    with w h e
  rw [multiplier,h,Pi.smul_apply,smul_eq_mul,e,jet_zero,gain,pow_succ',← mul_assoc,
    mul_inv_cancel₀ t.ne',one_mul]

end SparseLaw.Slightly.ConditionalJet.Parameters
