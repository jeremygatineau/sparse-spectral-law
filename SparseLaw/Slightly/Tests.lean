module

public import SparseLaw.Slightly.Compact
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The test functions x/(x+t), t x/(x+t)² and exp(-t/x)

The three functions, and the elementary limits of exp(±y) for y of order ε. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace SparseLaw.Slightly

/-- x/(x+t). -/
def Rt (t : ℝ) : ℝ → ℝ := fun x => x/(x+t)
/-- t x/(x+t)², the derivative of Rt in log x. -/
def Dt (t : ℝ) : ℝ → ℝ := fun x => t*x/(x+t)^2
/-- exp(-t/x), with the value 0 at x = 0. -/
def Pt (t : ℝ) : ℝ → ℝ := fun x => if x = 0 then 0 else Real.exp (-(t/x))

variable {t : ℝ}

lemma Rt_top : Tendsto (Rt t) atTop (𝓝 1) := by
  have : Tendsto (fun x : ℝ => 1 - t*(x+t)⁻¹) atTop (𝓝 (1-t*0)) :=
    ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id)).const_mul t).const_sub 1
  rw [mul_zero, sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop (-t)] with x hx
  have : x+t ≠ 0 := by linarith
  simp only [Rt]
  field_simp
  ring

lemma Rt_cont (ht : 0 < t) : ContinuousOn (Rt t) (Ici 0) := by
  have a : ContinuousOn (fun x : ℝ => x+t) (Ici 0) := by fun_prop
  exact continuousOn_id.div a fun x hx => (add_pos_of_nonneg_of_pos hx ht).ne'

lemma Rt_test (ht : 0 < t) : Test (Rt t) 1 := by
  refine ⟨Rt_cont ht, Rt_top, (0+t)⁻¹, ?_⟩
  have : Tendsto (fun x : ℝ => (x+t)⁻¹) (𝓝[>] 0) (𝓝 ((0+t)⁻¹)) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).add_const t).inv₀ (by rw [zero_add]; exact ht.ne')
  refine this.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) => ?_)
  simp only [Rt]; field_simp

lemma Dt_eq (x : ℝ) (hx : 0 ≤ x) (ht : 0 < t) : Dt t x = Rt t x * (1 - Rt t x) := by
  have : x+t ≠ 0 := by positivity
  simp only [Dt, Rt]; field_simp; ring

lemma Dt_test (ht : 0 < t) : Test (Dt t) 0 := by
  obtain ⟨k, hk⟩ := (Rt_test ht).zero
  have c : ContinuousOn (fun x => Rt t x * (1 - Rt t x)) (Ici 0) :=
    (Rt_cont ht).mul (continuousOn_const.sub (Rt_cont ht))
  have z : Tendsto (Rt t) (𝓝[>] 0) (𝓝 (Rt t 0)) :=
      ((Rt_cont ht 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto
  refine ⟨c.congr fun x hx => Dt_eq x hx ht, ?_, k*(1 - Rt t 0), ?_⟩
  · have : Tendsto (fun x => Rt t x * (1 - Rt t x)) atTop (𝓝 (1*(1-1))) := Rt_top.mul (Rt_top.const_sub 1)
    rw [sub_self, mul_zero] at this
    exact this.congr' ((eventually_ge_atTop 0).mono fun x hx => (Dt_eq x hx ht).symm)
  · refine (hk.mul (z.const_sub 1)).congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) => ?_)
    change _ = Dt t x/x
    rw [Dt_eq x hx.le ht]; ring

lemma Pt_test (ht : 0 < t) : Test (Pt t) 1 := by
  have z : Tendsto (fun x => Real.exp (-(t/x))/x) (𝓝[>] 0) (𝓝 0) := by
    have a : Tendsto (fun y : ℝ => t⁻¹ * (y^1 * Real.exp (-y))) atTop (𝓝 (t⁻¹*0)) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul _
    have b : Tendsto (fun x : ℝ => t/x) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero.const_mul_atTop ht
    rw [mul_zero] at a
    refine (a.comp b).congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) => ?_)
    simp only [Function.comp_apply]
    field_simp
  have e : ∀ x, 0 < x → Real.exp (-(t/x)) = Pt t x := fun x hx => (ite_eq_right hx.ne').symm
  refine ⟨fun x hx => ?_, ?_, 0, z.congr' (eventually_nhdsWithin_of_forall fun x hx => by rw [e x hx])⟩
  · rcases (show 0 ≤ x from hx).eq_or_lt with rfl | hx
    · rw [← insert_Ioi, continuousWithinAt_insert_self, ContinuousWithinAt,
        show Pt t 0 = 0 from ite_eq_left rfl]
      have := z.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
      rw [zero_mul] at this
      refine this.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) => ?_)
      rw [← e x hx]
      exact div_mul_cancel₀ _ hx.ne'
    · have : ContinuousAt (fun x => Real.exp (-(t/x))) x := by fun_prop (disch := exact hx.ne')
      exact (this.congr ((lt_mem_nhds hx).mono e)).continuousWithinAt
  · have : Tendsto (fun x : ℝ => Real.exp (-(t*x⁻¹))) atTop (𝓝 (Real.exp (-(t*0)))) :=
      (Real.continuous_exp.tendsto _).comp (tendsto_inv_atTop_zero.const_mul t).neg
    rw [mul_zero, neg_zero, Real.exp_zero] at this
    refine this.congr' ((eventually_gt_atTop 0).mono fun x hx => ?_)
    rw [← e x hx, div_eq_mul_inv]

/-- First and second order limits of the exponential function. -/
lemma exp_lim {y ε : ℕ → ℝ} {a : ℝ} (he : ∀ k, 0 < ε k) (he0 : Tendsto ε atTop (𝓝 0)) (hy : ∀ k, 0 ≤ y k)
    (h : Tendsto (fun k => y k/ε k) atTop (𝓝 a)) :
    Tendsto (fun k => (Real.exp (y k) - 1)/ε k) atTop (𝓝 a) ∧
      Tendsto (fun k => (Real.exp (-(y k)) - 1 + y k)/(ε k)^2) atTop (𝓝 (a^2/2)) := by
  have y0 : Tendsto y atTop (𝓝 0) := by
    have := h.mul he0
    rw [mul_zero] at this
    exact this.congr fun k => div_mul_cancel₀ _ (he k).ne'
  constructor
  · have u := h.mul ((Real.continuous_exp.tendsto 0).comp y0)
    rw [Real.exp_zero, mul_one] at u
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h u (fun k => ?_) fun k => ?_
    · exact div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (y k)]) (he k).le
    · simp only [Function.comp_apply]
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (he k).le
      have := Real.add_one_le_exp (-(y k))
      have e : Real.exp (-(y k)) * Real.exp (y k) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (y k)]
  · have q : Tendsto (fun k => (y k/ε k)^2/2) atTop (𝓝 (a^2/2)) := (h.pow 2).div_const 2
    have r : Tendsto (fun k => (y k/ε k)^2 * y k) atTop (𝓝 0) := by simpa using (h.pow 2).mul y0
    have D : Tendsto (fun k => (Real.exp (-(y k)) - 1 + y k)/(ε k)^2 - (y k/ε k)^2/2) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ r
      filter_upwards [y0.eventually (gt_mem_nhds one_pos)] with k hk
      have B := Real.exp_bound (x := -(y k)) (by rw [abs_neg, abs_of_nonneg (hy k)]; exact hk.le) (n := 3)
          (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial, abs_neg, abs_of_nonneg (hy k)] at B
      have e2 : 0 < (ε k)^2 := pow_pos (he k) 2
      rw [show (Real.exp (-(y k)) - 1 + y k)/(ε k)^2 - (y k/ε k)^2/2 = (Real.exp (-(y k)) - (1 + -(y k) +
          (y k)^2/2))/(ε k)^2 by
        field_simp; ring, Real.norm_eq_abs, abs_div, abs_of_pos e2, div_pow, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right (B.trans ?_) e2.le
      have := pow_nonneg (hy k) 3
      nlinarith
    simpa using D.add q

end SparseLaw.Slightly
