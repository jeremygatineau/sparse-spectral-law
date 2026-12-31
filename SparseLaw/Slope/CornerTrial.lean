module

public import SparseLaw.Slope.CornerMean

@[expose] public section


/-! # The conditional trial at all bounded degrees -/
open MeasureTheory Set Real
open scoped NNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner.Trial
open PoissonLaw Stationary

lemma lambda_max {d : ℝ≥0} {D : ℝ} (T : Trial d D) :
    T.lambda ≤ moment T.V 2 / (T.q:ℝ) := by
  have i : Integrable (fun z => z.1*z.2^2) (T.V.law.prod T.V.law) := T.v_int.mul_prod (T.vm 2)
  have p := T.qp
  have l := T.dpow
  rw [lambda]
  have j : (∫ z, z.1*z.2^2 ∂T.V.law.prod T.V.law) = moment T.V 2 := by
    rw [integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y^2),T.mean_v,one_mul]
    rfl
  rw [← j,← integral_div]
  refine integral_mono_ae T.lambda_int (i.div_const _) ?_
  filter_upwards [T.vpn] with z h
  obtain ⟨a,b⟩ := h
  unfold F update
  rw [← mul_div_assoc,mul_assoc,← sq]
  exact div_le_div_of_nonneg_left (by positivity) p (le_add_of_nonneg_right (by positivity))

theorem trial_bounds (D : ℝ) :
    ∃ η > (0:ℝ), ∃ c > (0:ℝ), ∀ {d : ℝ≥0} (T : Trial d D), T.w ≤ η →
      0 < T.μ ∧ c*T.w ≤ T.δ ∧ T.δ ≤ 2*T.w ∧ T.w = T.δ*T.lambda := by
  obtain ⟨M,m,h⟩ := uniform D 2
  have p := zero_lt_one.trans_le m
  refine ⟨(1/2)/M,by positivity,(2*M)⁻¹,by positivity,?_⟩
  intro d T a
  refine ⟨T.pos,?_,(T.delta_bound (h T).1 ((le_div_iff₀ p).mp a)).1,T.balance⟩
  have w := (T.lambda_max.trans (div_le_div₀ p.le (h T).1 (by norm_num) T.half))
  rw [inv_mul_le_iff₀ (by positivity),T.balance,mul_comm (2*M)]
  exact mul_le_mul_of_nonneg_left (w.trans_eq (by ring)) T.dpow.le

end SparseLaw.Slope.Survival.Corner.Trial
