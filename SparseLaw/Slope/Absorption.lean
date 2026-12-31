module

public import SparseLaw.Slope.ResidualPower
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # A single deletion estimate for upper and lower moments -/
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Base
open Power PoissonLaw Survival Stationary
local notation "E" => ENNReal.ofReal

variable (b : Base) {p r M c : ℝ}

lemma sum_nn : ∀ᵐ x ∂b.inputs, 0 ≤ x := input_nn b.d le_rfl b.law.nonneg

def multiplier (p r : ℝ) := (b.d:ℝ)*gain b.d p r
lemma multi_nn : 0 ≤ b.multiplier p r := mul_nonneg b.dp.le (zero_le_one.trans (le_max_left ..))

lemma deleted (hp : 0 < p) (hr : r ≤ 1) (n : r ≠ 0) (hm : 0 ≤ M)
    {S : Set ℝ} (m : MeasurableSet S)
    (down : ∀ ⦃x y⦄, 0 ≤ x → x ≤ y → y ∈ S → x ∈ S) :
    (∫ v, S.indicator (T p r M) v ∂b.inputs) ≤
      b.inputs.real S * (b.multiplier p r * ∫ x, T 1 r M x ∂b.a.law) := by
  let f := S.indicator (T p r M)
  let g := T 1 r M
  let F := fun v => E (f v/v)
  have i : Integrable f b.inputs := (Power.int b.sum_nn hp r hm).indicator m
  have j : Integrable g b.a.law := Power.int b.law.nonneg one_pos r hm
  have mf : Measurable f := (Power.mt _ _ _).indicator m
  have mg : Measurable g := Power.mt _ _ _
  have i0 : 0 ≤ᵐ[b.inputs] f := by
    filter_upwards [b.sum_nn] with x h
    by_cases hx : x ∈ S
    · simpa [f,hx] using (Power.nonneg (r := r) hp hm h)
    simp [f,hx]
  have j0 : 0 ≤ᵐ[b.a.law] g := b.law.nonneg.mono fun _ h => nonneg one_pos hm h
  have e : E (∫ x, f x ∂b.inputs) = ∫⁻ v, E (v-0)*F v ∂b.inputs := by
    rw [ofReal_integral_eq_lintegral_ofReal i i0]
    refine lintegral_congr_ae (b.sum_nn.mono fun v h => ?_)
    dsimp only [F]
    rw [sub_zero,← ENNReal.ofReal_mul h]
    rcases h.eq_or_lt with e|e
    · simp [← e,f,indicator,zero n hm]
    rw [mul_div_cancel₀ _ e.ne']
  let C := b.multiplier p r * ∫ x, g x ∂b.a.law
  have c0 : 0 ≤ C := mul_nonneg b.multi_nn (integral_nonneg_of_ae j0)
  have k : E C = ∫⁻ y, E (b.multiplier p r * g y) ∂b.a.law := by
    unfold C
    rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal (j.const_mul _)
      (j0.mono fun _ h => mul_nonneg b.multi_nn h)]
  have l := mecke b.d 0 b.a b.dp b.law.nonneg (F := F) (by unfold F; fun_prop)
  change E (∫ x, f x ∂b.inputs) = _ at e
  rw [inputs,l,← inputs] at e
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg measureReal_nonneg c0)).mp
  change E (∫ x, f x ∂b.inputs) ≤ E (b.inputs.real S * C)
  rw [e, ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal,mul_comm,
    ← setLIntegral_const,← lintegral_indicator m]
  refine lintegral_mono_ae (b.sum_nn.mono fun v hv => ?_)
  rw [k]
  by_cases h : v ∈ S
  · rw [indicator_of_mem h]
    refine lintegral_mono_ae (b.law.nonneg.mono fun y hy => ?_)
    dsimp only [F]
    rw [← ENNReal.ofReal_mul hy]
    exact ENNReal.ofReal_le_ofReal (by
      simpa [h,multiplier,g,f] using residual down b.dp hp hm hr hv hy)
  · rw [indicator_of_notMem h]
    refine le_of_eq (lintegral_eq_zero_of_ae_eq_zero (b.law.nonneg.mono fun y hy => ?_))
    have z : v+y/b.d ∉ S := fun t => h (down hv
      (le_add_of_nonneg_right (div_nonneg hy b.dp.le)) t)
    simp [F,f,z]

lemma all_inputs (hp : 0 < p) (hr : r ≤ 1) (n : r ≠ 0) (hm : 0 ≤ M) :
    (∫ v, T p r M v ∂b.inputs) ≤ b.multiplier p r * ∫ x, T 1 r M x ∂b.a.law := by
  simpa using b.deleted hp hr n hm MeasurableSet.univ (fun _ _ _ _ _ => mem_univ _)

theorem threshold :
    ∃ c > (0:ℝ), ∃ r ∈ Ioc (0:ℝ) 1,
      b.inputs.real (Icc 0 c) * b.multiplier b.q r < 1 ∧
      b.inputs.real (Icc 0 c) * b.multiplier b.q (-r) < 1 := by
  let v (n : ℕ) := 1/((n:ℝ)+1)
  have p n : 0 < v n := by unfold v; positivity
  have U : ⋂ n, Icc 0 (v n) = {(0:ℝ)} := by
    ext x
    simp only [mem_iInter,mem_Icc,mem_singleton_iff]
    refine ⟨fun h => le_antisymm (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n => (h n).2)) (h 0).1, fun h n => h.symm ▸ ⟨le_rfl,(p n).le⟩⟩
  have t := tendsto_measure_iInter_atTop (μ := b.inputs) (s := fun n => Icc 0 (v n))
    (fun _ => measurableSet_Icc.nullMeasurableSet)
    (fun i j e => Icc_subset_Icc le_rfl (by unfold v; gcongr)) ⟨0,measure_ne_top _ _⟩
  rw [U] at t
  obtain ⟨n,l⟩ := (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp t).const_mul (b.d:ℝ)
    |>.eventually (gt_mem_nhds b.gap)).exists
  let f := fun r => b.inputs.real (Icc 0 (v n)) * b.multiplier b.q r
  have cf : Continuous f := by
    have h := b.dp
    have j := b.hq
    unfold f multiplier gain
    fun_prop (disch := positivity)
  have j : f 0 < 1 := by
    simp only [f,multiplier,gain,Real.rpow_zero,max_self,mul_one,mul_comm]
    exact l
  have V := (cf.continuousAt (x := 0)).eventually (gt_mem_nhds j)
  have W := (continuous_neg.continuousAt (x := (0:ℝ))).eventually (by simpa using V :
    ∀ᶠ r in 𝓝 (-(0:ℝ)), f r < 1)
  have j₁ : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨r,h,A,B⟩ := (j₁.and ((V.and W).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_,p n,r,h,A,B⟩

end SparseLaw.Slope.LogInsert.Base
