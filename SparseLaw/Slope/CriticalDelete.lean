module

public import SparseLaw.Slope.CriticalMass

@[expose] public section


/-! # Reciprocal deletion with two survival events

For a residual sum above c, the share of the deleted mark is at
most one. Its contribution costs d (q/c)^r only when this mark is
positive. The two independent positive events cost at most s².
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
open Power PoissonLaw Survival Stationary
local notation "E" => ENNReal.ofReal

lemma Power.large {d p c r M v y : ℝ} (pd : 0 < d) (hp : 0 < p) (hc : 0 < c)
    (hr : 0 < r) (h : c < v) (i : 0 ≤ y) :
    y*(T p (-r) M (v+y/d)/(v+y/d)) ≤ (Ioi 0).indicator (fun _ => d*(p/c)^r) y := by
  rcases i.eq_or_lt with e|j
  · simp [← e]
  rw [indicator_of_mem (show y ∈ Ioi 0 from j),← mul_div_assoc]
  have z := h.trans_le (le_add_of_nonneg_right (div_pos j pd).le)
  have t := hc.trans z
  have l : T p (-r) M (v+y/d) ≤ (p/c)^r := by
    rw [T,Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity),inv_div]
    exact (min_le_left _ _).trans (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hp.le hc z.le) hr.le)
  rw [div_le_iff₀ t]
  refine (mul_le_mul_of_nonneg_left l i).trans ?_
  have k : y ≤ d*(v+y/d) := by
    rw [mul_add,mul_div_cancel₀ _ pd.ne']
    exact le_add_of_nonneg_left (mul_nonneg pd.le (hc.trans h).le)
  exact (mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ (p/c)^r)).trans_eq (by ring)

namespace Base
variable (b : Base) {c r M s : ℝ} {z : RealLaw}

lemma active_sum (H : Split s b.a z) : b.inputs.real (Ioi 0) = s := by
  obtain ⟨_,h,_⟩ := H.inputs b.law b.dp b.hq
  exact h.real_pos

lemma input_tail (H : Split s b.a z) (hc : 0 < c) : b.inputs.real (Ioi c) ≤ s := by
  rw [← b.active_sum H]
  exact measureReal_mono (Ioi_subset_Ioi hc.le)

lemma reciprocal_deleted (H : Split s b.a z) (hc : 0 < c) (hr : 0 < r) (hm : 0 ≤ M) :
    (∫ v, T b.q (-r) M v ∂b.inputs) ≤
      b.inputs.real (Iic c)*(b.multiplier b.q (-r) * ∫ y, T 1 (-r) M y ∂b.a.law) +
      s^2*((b.d:ℝ)*(b.q/c)^r) := by
  let f := T b.q (-r) M
  let g := T 1 (-r) M
  let F := fun v => E (f v/v)
  let K := (b.d:ℝ)*(b.q/c)^r
  let C := b.multiplier b.q (-r) * ∫ y, g y ∂b.a.law
  have k0 : 0 ≤ K := by have := b.dp; have := b.hq; unfold K; positivity
  have i := Power.int b.sum_nn b.hq (-r) hm
  have j := Power.int b.law.nonneg one_pos (-r) hm
  have i0 : 0 ≤ᵐ[b.inputs] f := b.sum_nn.mono fun _ h => nonneg b.hq hm h
  have j0 : 0 ≤ᵐ[b.a.law] g := b.law.nonneg.mono fun _ h => nonneg one_pos hm h
  have c0 : 0 ≤ C := mul_nonneg b.multi_nn (integral_nonneg_of_ae j0)
  have e : E (∫ x, f x ∂b.inputs) = ∫⁻ v, E (v-0)*F v ∂b.inputs := by
    rw [ofReal_integral_eq_lintegral_ofReal i i0]
    refine lintegral_congr_ae (b.sum_nn.mono fun v h => ?_)
    dsimp only [F]
    rw [sub_zero,← ENNReal.ofReal_mul h]
    rcases h.eq_or_lt with a|a
    · simp [← a,f,zero (neg_ne_zero.mpr hr.ne') hm]
    rw [mul_div_cancel₀ _ a.ne']
  have l := mecke b.d 0 b.a b.dp b.law.nonneg (F := F) (by unfold F f T; fun_prop)
  rw [inputs,l,← inputs] at e
  have U (v : ℝ) (hv : 0 ≤ v) :
      (∫⁻ y, E y * F (v + y/b.d) ∂b.a.law) ≤
      (Iic c).indicator (fun _ => E C) v + (Ioi c).indicator (fun _ => E (s*K)) v := by
    rcases le_or_gt v c with a|a
    · rw [indicator_of_mem (show v ∈ Iic c from a),indicator_of_notMem (notMem_Ioi.mpr a),add_zero]
      unfold C
      rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal (j.const_mul _)
        (j0.mono fun _ h => mul_nonneg b.multi_nn h)]
      apply lintegral_mono_ae
      filter_upwards [b.law.nonneg] with y hy
      dsimp only [F]
      rw [← ENNReal.ofReal_mul hy]
      exact ENNReal.ofReal_le_ofReal (by
        simpa [f,g,multiplier] using residual (S := univ) (fun _ _ _ _ _ => mem_univ _)
          b.dp b.hq hm (show -r ≤ 1 by linarith) hv hy)
    rw [indicator_of_notMem (notMem_Iic.mpr a),zero_add,indicator_of_mem (show v ∈ Ioi c from a)]
    let W := (Ioi 0).indicator (fun _ : ℝ => K)
    have w : (∫ y, W y ∂b.a.law) = s*K := by
      unfold W
      rw [integral_indicator_const _ measurableSet_Ioi,H.real_pos,smul_eq_mul]
    rw [← w,ofReal_integral_eq_lintegral_ofReal ((integrable_const _).indicator measurableSet_Ioi)
      (.of_forall fun _ => indicator_nonneg (fun _ _ => k0) _)]
    apply lintegral_mono_ae
    filter_upwards [b.law.nonneg] with y hy
    dsimp only [F]
    rw [← ENNReal.ofReal_mul hy]
    exact ENNReal.ofReal_le_ofReal (Power.large b.dp b.hq hc hr a hy)
  have h := lintegral_mono_ae (b.sum_nn.mono U)
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Iic),
    lintegral_indicator_const measurableSet_Iic,lintegral_indicator_const measurableSet_Ioi,← e] at h
  have h' := ENNReal.toReal_mono (ne_of_lt (by finiteness)) h
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae i0),ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal c0,
    ENNReal.toReal_ofReal (mul_nonneg H.pos.le k0)] at h'
  rw [mul_comm C] at h'
  refine h'.trans (add_le_add le_rfl ?_)
  have w := mul_le_mul_of_nonneg_left (b.input_tail H hc) (mul_nonneg H.pos.le k0)
  change _ ≤ s^2*K
  exact w.trans_eq (by ring)

end Base
end SparseLaw.Slope.LogInsert
