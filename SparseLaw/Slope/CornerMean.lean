module

public import SparseLaw.Slope.CornerIntegrate

@[expose] public section


/-! # Uniform normalization and the radial ratio -/
open MeasureTheory Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner.Trial
open PoissonLaw Stationary LogInsert Segment
variable {d : ℝ≥0} {D : ℝ} (T : Trial d D)

lemma dpow : 0 < T.δ := pow_pos T.pos _
lemma mean_f : (∫ z, T.F z ∂T.U.law.prod T.U.law) = s d := by
  have h := split_moment T.xp T.xm one_ne_zero
  rw [one,T.unit,mul_one,← T.normalized.2,
    integral_map (PoissonLaw.measurable_update _ _).aemeasurable (by fun_prop)] at h
  exact h
lemma mean_u : (∫ x, x ∂T.U.law) = s d := by
  rw [← one,split_moment T.up T.um one_ne_zero,T.input_unit,mul_one]
lemma u_int : Integrable id T.U.law := by simpa using! T.um 1
lemma f_int : Integrable T.F (T.U.law.prod T.U.law) := by
  have h : Integrable id T.X.law := by simpa using! T.xm 1
  rw [← T.normalized.2,integrable_map_measure measurable_id.aestronglyMeasurable
    (measurable_update _ _).aemeasurable] at h
  exact h

theorem balance : T.w = T.δ*T.lambda := by
  have j : (∫ z, z.1*z.2*T.F z ∂T.U.law.prod T.U.law) = s d*(s d*T.lambda) := by
    rw [switch T.up.pos T.up.le T.up.law
      (fun y => by simp) (by simp) T.lambda_int]
    simp [lambda]
  have e : (∫ z, z.2 - (T.q:ℝ)*T.F z ∂T.U.law.prod T.U.law) =
      T.δ*(∫ z, z.1*z.2*T.F z ∂T.U.law.prod T.U.law) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [T.positive_pair] with z h
    have p := T.qp
    have t := T.dpow
    obtain ⟨a,b⟩ := h
    unfold F update
    field_simp
    ring
  have i : Integrable (fun z : ℝ × ℝ => z.2) (T.U.law.prod T.U.law) :=
    T.u_int.comp_snd _
  rw [integral_sub i (T.f_int.const_mul _),integral_const_mul,T.mean_f,j,integral_prod_symm _ i]
    at e
  simp only [integral_const,probReal_univ,one_smul,T.mean_u] at e
  rw [T.price] at e
  apply mul_left_cancel₀ (pow_ne_zero 2 (sp T.hd).ne')
  linarith only [e]

lemma theta_bounds : 0 ≤ T.theta ∧ T.theta ≤ 2 := by
  refine ⟨integral_nonneg_of_ae (T.vpn.mono fun z p => mul_nonneg p.1 (T.f_bound p).1),?_⟩
  have g : Integrable (fun z => z.1*z.2) (T.V.law.prod T.V.law) := T.v_int.mul_prod T.v_int
  have h := integral_mono_ae T.theta_int (g.const_mul (2:ℝ)) (T.vpn.mono fun z p =>
    (mul_le_mul_of_nonneg_left (T.f_bound p).2 p.1).trans_eq (by ring))
  rw [integral_const_mul,integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y),T.mean_v] at h
  simpa [theta] using h

lemma lambda_min : 1 ≤ T.lambda*((T.q:ℝ)+T.δ*moment T.V 2) := by
  let b := (T.q:ℝ)+T.δ*moment T.V 2
  have p := T.qp
  have t := T.dpow
  have n := nn T.vnn 2
  have bp : 0 < b := by unfold b; positivity
  have i : Integrable (fun z => z.1*z.2) (T.V.law.prod T.V.law) := T.v_int.mul_prod T.v_int
  have j : Integrable (fun z => z.1^2*z.2) (T.V.law.prod T.V.law) := (T.vm 2).mul_prod T.v_int
  have k : Integrable (fun z => z.1) (T.V.law.prod T.V.law) := T.v_int.comp_fst _
  have v : Integrable (fun z => (T.q:ℝ)*z.1 + T.δ*(z.1^2*z.2)) (T.V.law.prod T.V.law) :=
    (k.const_mul _).add (j.const_mul _)
  have h : (∫ z, 2*b*(z.1*z.2) ∂T.V.law.prod T.V.law) ≤
      ∫ z, b^2*(z.1*z.2*T.F z) + ((T.q:ℝ)*z.1 + T.δ*(z.1^2*z.2)) ∂T.V.law.prod T.V.law := by
    refine integral_mono_ae (i.const_mul _) ((T.lambda_int.const_mul _).add
      ((k.const_mul _).add (j.const_mul _))) ?_
    filter_upwards [T.vpn] with z h
    obtain ⟨a,c⟩ := h
    have q : 0 < (T.q:ℝ)+T.δ*z.1*z.2 := by positivity
    unfold F update
    field_simp
    nlinarith only [mul_nonneg a (sq_nonneg (b*z.2-((T.q:ℝ)+T.δ*z.1*z.2)))]
  rw [integral_const_mul,integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y),T.mean_v,
    integral_add (T.lambda_int.const_mul _) v,
    integral_add (k.const_mul _) (j.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_prod _ k,integral_prod_mul (fun x : ℝ => x^2) (fun y : ℝ => y),T.mean_v] at h
  simp only [integral_const,probReal_univ,one_smul,T.mean_v,mul_one] at h
  apply (mul_le_mul_iff_right₀ bp).mp
  change b*1 ≤ b*(T.lambda*b)
  change 2*b ≤ b^2*T.lambda + b at h
  linarith only [h]

lemma delta_bound {M : ℝ} (m : moment T.V 2 ≤ M) (a : T.w*M ≤ 1/2) :
    T.δ ≤ 2*T.w ∧ 1/2 ≤ T.lambda := by
  have h := mul_le_mul_of_nonneg_left T.lambda_min T.dpow.le
  rw [← mul_assoc,← T.balance,mul_add] at h
  have j : T.δ ≤ 2*T.w := by
    linarith only [h,mul_le_of_le_one_right T.wp.le T.ql,
      mul_le_mul_of_nonneg_left a T.dpow.le,
      mul_le_mul_of_nonneg_left m (mul_nonneg T.wp.le T.dpow.le)]
  exact ⟨j,(mul_le_mul_iff_right₀ T.dpow).mp (by rw [← T.balance]; linarith only [j])⟩

end SparseLaw.Slope.Survival.Corner.Trial
