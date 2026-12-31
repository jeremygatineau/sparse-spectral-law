module

public import SparseLaw.Slightly.Balance
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The logistic law

For large x the recursion of the profile simplifies on a logarithmic scale: x + y becomes max(x,y), and
1/(1/x + y) becomes min(x, 1/y). With these operations and c = 1 the recursion has an explicit fixed law,
the law of u/(1-u) for a uniform u in (0,1) (`logistic_fixed`). Its logarithm has the logistic law. Let F(z)
= z/(1+z) be the distribution function. Before the growth the distribution function is H = F²/3 + (2/3)(1 -
(1-F)²), since 1/y has the same law as y. The equation F(z) = ∫ exp(-s) H(z exp(-s/3)) ds holds since F + z
F'/3 = H. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly

/-- The operations max(x,y) and min(x,1/y). -/
def trop (b : Bool) (z : Two) : ℝ≥0∞ := if b then max z.1 z.2 else min z.1 z.2⁻¹

lemma trop_cont (b : Bool) : Continuous (trop b) := by
  cases b
  · exact continuous_fst.min (continuous_inv.comp continuous_snd)
  · exact continuous_fst.max continuous_snd

/-- The point u/(1-u). -/
def pt (u : ℝ) : ℝ≥0∞ := ENNReal.ofReal (u/(1-u))

private lemma pt_meas : Measurable pt := by unfold pt; fun_prop

/-- **The logistic law** on a multiplicative scale. -/
def logistic : Measure ℝ≥0∞ := (volume.restrict (Ioo 0 1)).map pt

instance : IsProbabilityMeasure logistic := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0:ℝ) 1)) := ⟨by simp⟩
  exact (Measure.isProbabilityMeasure_map_iff pt_meas.aemeasurable).2 this

private lemma mass {A : Set ℝ≥0∞} (hA : MeasurableSet A) {B : Set ℝ} (h : ∀ u,
    0 < u → u < 1 → (pt u ∈ A ↔ u ∈ B))
    (hB : B ⊆ Ioo 0 1) : logistic A = volume B := by
  rw [logistic, Measure.map_apply pt_meas hA, Measure.restrict_apply (pt_meas hA)]
  congr 1
  ext u
  exact ⟨fun ⟨a, b⟩ => (h u b.1 b.2).1 a, fun a => ⟨(h u (hB a).1 (hB a).2).2 a, hB a⟩⟩

lemma logistic_Iic {w : ℝ} (hw : 0 ≤ w) : logistic (Iic (ENNReal.ofReal w)) = ENNReal.ofReal (w/(1+w)) := by
  have w1 : 0 < 1 + w := by linarith
  rw [mass (B := Ioc 0 (w/(1+w))) measurableSet_Iic, Real.volume_Ioc, sub_zero]
  · intro u u0 u1
    rw [mem_Iic, pt, ENNReal.ofReal_le_ofReal_iff hw, div_le_iff₀ (by linarith), mem_Ioc, le_div_iff₀ w1]
    exact ⟨fun h => ⟨u0, by linarith⟩, fun h => by linarith [h.2]⟩
  · exact fun u hu => ⟨hu.1, hu.2.trans_lt (by rw [div_lt_one w1]; linarith)⟩

private lemma logistic_inv {w : ℝ} (hw : 0 ≤ w) : logistic {y | ENNReal.ofReal w < y⁻¹} = ENNReal.ofReal
    (1/(1+w)) := by
  have w1 : 0 < 1 + w := by linarith
  rw [mass (B := Ioo 0 (1/(1+w))) (measurableSet_lt measurable_const measurable_inv), Real.volume_Ioo,
      sub_zero]
  · intro u u0 u1
    have v0 : 0 < 1 - u := by linarith
    rw [mem_ofPred_eq, pt, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_div,
        ENNReal.ofReal_lt_ofReal_iff (by positivity),
      lt_div_iff₀ u0, mem_Ioo, lt_div_iff₀ w1]
    exact ⟨fun h => ⟨u0, by linarith⟩, fun h => by linarith [h.2]⟩
  · exact fun u hu => ⟨hu.1, hu.2.trans_le (by rw [div_le_one w1]; linarith)⟩

/-- The logistic law has no atoms. -/
instance : NullSingletonClass logistic := ⟨fun x => by
  rw [logistic, Measure.map_apply pt_meas (measurableSet_singleton x),
      Measure.restrict_apply (pt_meas (measurableSet_singleton x))]
  refine Set.Subsingleton.measure_zero (fun u hu v hv => ?_) _
  have e : pt u = pt v := hu.1.trans hv.1.symm
  have u1 : 0 < 1 - u := by linarith [hu.2.2]
  have v1 : 0 < 1 - v := by linarith [hv.2.2]
  have u0 := hu.2.1
  have v0 := hv.2.1
  rw [pt, pt, ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity), div_eq_div_iff u1.ne' v1.ne'] at e
  linarith⟩

lemma logistic_tame : Tame logistic := by
  have p : ∀ᵐ u ∂volume.restrict (Ioo (0:ℝ) 1), u ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  constructor
  · refine (ae_map_iff pt_meas.aemeasurable
      ((measurableSet_singleton 0).compl.inter (measurableSet_singleton ∞).compl)).2 ?_
    refine p.mono fun u hu => ⟨?_, ENNReal.ofReal_ne_top⟩
    exact (ENNReal.ofReal_pos.2 (div_pos hu.1 (by linarith [hu.2]))).ne'
  · refine (integrable_map_measure lg_meas.aestronglyMeasurable pt_meas.aemeasurable).2 ?_
    have a : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
    have b : IntervalIntegrable (fun u => Real.log (1-u)) volume 0 1 := by
        simpa using (a.comp_sub_left 1).symm
    have i := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 a).sub
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 b)
    refine i.congr (p.mono fun u hu => ?_)
    have u1 : 0 < 1 - u := by linarith [hu.2]
    simp only [Pi.sub_apply, Function.comp_apply, lg, pt]
    rw [ENNReal.toReal_ofReal (div_pos hu.1 u1).le, Real.log_div hu.1.ne' u1.ne']

/-- The distribution function before the growth. -/
private def H (w : ℝ) : ℝ := (4*w+3*w^2)/(3*(1+w)^2)

private lemma mix_Iic {w : ℝ} (hw : 0 ≤ w) : mix1 trop logistic (Iic (ENNReal.ofReal w)) = ENNReal.ofReal
    (H w) := by
  have w1 : 0 < 1 + w := by linarith
  have F0 : 0 ≤ w/(1+w) := by positivity
  have F1 : w/(1+w) ≤ 1 := by rw [div_le_one w1]; linarith
  have m b := (trop_cont b).measurable
  have a : (logistic.prod logistic) (trop true ⁻¹' Iic (ENNReal.ofReal w)) = ENNReal.ofReal ((w/(1+w))^2) := by
    rw [show trop true ⁻¹' Iic (ENNReal.ofReal w) = Iic (ENNReal.ofReal w) ×ˢ Iic (ENNReal.ofReal w) by
      ext z; simp [trop, Prod.le_def], Measure.prod_prod, logistic_Iic hw, sq, ENNReal.ofReal_mul F0]
  have b : (logistic.prod logistic) (trop false ⁻¹' Iic (ENNReal.ofReal w)) = ENNReal.ofReal
      (1 - (1/(1+w))^2) := by
    have c : (logistic.prod logistic) (trop false ⁻¹' Iic (ENNReal.ofReal w))ᶜ = ENNReal.ofReal
        ((1/(1+w))^2) := by
      rw [show (trop false ⁻¹' Iic (ENNReal.ofReal w))ᶜ =
          (Iic (ENNReal.ofReal w))ᶜ ×ˢ {y | ENNReal.ofReal w < y⁻¹} by
        ext z; simp [trop], Measure.prod_prod, logistic_inv hw,
          prob_compl_eq_one_sub measurableSet_Iic, logistic_Iic hw,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ F0, sq, ENNReal.ofReal_mul (by positivity)]
      congr 2; field_simp; ring
    have mS : MeasurableSet (trop false ⁻¹' Iic (ENNReal.ofReal w)) := m false measurableSet_Iic
    rw [← compl_compl (trop false ⁻¹' _), prob_compl_eq_one_sub mS.compl, c, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ (sq_nonneg _)]
  have s1 : 0 ≤ 1 - (1/(1+w))^2 := by
    have : 1/(1+w) ≤ 1 := by rw [div_le_one w1]; linarith
    have : 0 ≤ 1/(1+w) := by positivity
    nlinarith
  rw [mix1, add_apply, smul_apply, smul_apply, Measure.map_apply (m _) measurableSet_Iic,
      Measure.map_apply (m _) measurableSet_Iic,
    a, b, smul_eq_mul, smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold H; field_simp; ring

private lemma H_int {z : ℝ} (hz : 0 ≤ z) : ∫⁻ s, ENNReal.ofReal (H (z*Real.exp (-(1/3*s)))) ∂expo =
    ENNReal.ofReal (z/(1+z)) := by
  have p (s : ℝ) : 0 ≤ z*Real.exp (-(1/3*s)) := by positivity
  have H0 {w : ℝ} (hw : 0 ≤ w) : 0 ≤ H w := by unfold H; positivity
  have H1 {w : ℝ} (hw : 0 ≤ w) : H w ≤ 2 := by
    unfold H; rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg w]
  have m : Measurable fun s => H (z*Real.exp (-(1/3*s))) := by unfold H; fun_prop
  have i : Integrable (fun s => H (z*Real.exp (-(1/3*s)))) expo :=
    .of_bound m.aestronglyMeasurable 2
        (.of_forall fun s => by rw [Real.norm_of_nonneg (H0 (p s))]; exact H1 (p s))
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun s => H0 (p s)), expo_integral]
  congr 1
  let f : ℝ → ℝ := fun s => -(Real.exp (-s) * (z*Real.exp (-(1/3*s))/(1+z*Real.exp (-(1/3*s)))))
  have d s : HasDerivAt f (Real.exp (-s) * H (z*Real.exp (-(1/3*s)))) s := by
    have d1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_neg s).exp
    have d2 : HasDerivAt (fun s : ℝ => z*Real.exp (-(1/3*s))) (z*(Real.exp (-(1/3*s))*(-(1/3)))) s := by
      have := (((hasDerivAt_id' s).const_mul (1/3:ℝ)).neg.exp).const_mul z
      simpa using this
    have q := p s
    have n : 1 + z*Real.exp (-(1/3*s)) ≠ 0 := by positivity
    refine ((d1.mul (d2.div (d2.const_add 1) n)).neg).congr_deriv ?_
    simp only [Pi.div_apply]
    unfold H
    generalize Real.exp (-(1/3*s)) = e at *
    field_simp; ring
  have l : Tendsto f atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun s => ?_) (Real.tendsto_exp_neg_atTop_nhds_zero)
    have q := p s
    simp only [f, norm_neg, norm_mul, Real.norm_of_nonneg (Real.exp_pos (-s)).le]
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (div_le_one_of_le₀ (by linarith) (by positivity))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun s _ => d s)
    (fun s _ => mul_nonneg (Real.exp_pos _).le (H0 (p s))) l]
  simp [f]

/-- **The logistic law is fixed.** -/
theorem logistic_fixed : (expo.prod (mix1 trop logistic)).map (fun z => grow 1 z.1 * z.2) = logistic := by
  have m b := (trop_cont b).measurable
  have pm : IsProbabilityMeasure (mix1 trop logistic) := by
    constructor
    rw [mix1, add_apply, smul_apply, smul_apply, Measure.map_apply (m _) .univ, Measure.map_apply (m _) .univ,
      preimage_univ, preimage_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one, third_add]
  have : IsProbabilityMeasure ((expo.prod (mix1 trop logistic)).map fun z => grow 1 z.1 * z.2) :=
    (Measure.isProbabilityMeasure_map_iff step_meas.aemeasurable).2 inferInstance
  refine Measure.ext_of_Iic _ _ fun a => ?_
  by_cases ha : a = ∞
  · rw [ha, Iic_top, measure_univ, measure_univ]
  obtain ⟨z, hz, rfl⟩ : ∃ z : ℝ, 0 ≤ z ∧ a = ENNReal.ofReal z :=
      ⟨a.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal ha).symm⟩
  rw [Measure.map_apply step_meas measurableSet_Iic, Measure.prod_apply (step_meas measurableSet_Iic),
      logistic_Iic hz, ← H_int hz]
  refine lintegral_congr fun s => ?_
  rw [← mix_Iic (by positivity)]
  congr 1
  ext O
  rw [mem_preimage, mem_preimage, mem_Iic, mem_Iic, mul_comm,
      ← ENNReal.le_div_iff_mul_le (.inl grow_ne_zero) (.inl grow_ne_top),
    grow, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), Real.exp_neg, div_eq_mul_inv]

/-- The product of two independent logistic points is larger than one with probability 1/2. -/
lemma logistic_half : (logistic.prod logistic) {z | 1 < z.1*z.2} = ENNReal.ofReal (1/2) := by
  have mS : MeasurableSet {z : Two | 1 < z.1*z.2} :=
      measurableSet_lt measurable_const (measurable_fst.mul measurable_snd)
  have e : ∀ t ∈ Ioo (0:ℝ) 1, logistic (Prod.mk (pt t) ⁻¹' {z : Two | 1 < z.1*z.2}) = ENNReal.ofReal t :=
      fun t ht => by
    rw [mass (B := Ioo (1-t) 1) (measurable_prodMk_left mS), Real.volume_Ioo, sub_sub_cancel]
    · intro u u0 u1
      have u2 : 0 < 1 - u := by linarith
      have t2 : 0 < 1 - t := by linarith [ht.2]
      have t0 := ht.1
      rw [mem_preimage, mem_ofPred_eq, pt, pt, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one, div_mul_div_comm, lt_div_iff₀
            (by positivity), mem_Ioo]
      exact ⟨fun h => ⟨by nlinarith, u1⟩, fun h => by nlinarith [h.1]⟩
    · exact fun u hu => ⟨by linarith [hu.1, ht.2], hu.2⟩
  rw [Measure.prod_apply mS]
  have k : ∫⁻ x, logistic (Prod.mk x ⁻¹' {z : Two | 1 < z.1*z.2}) ∂logistic =
      ∫⁻ t in Ioo 0 1, logistic (Prod.mk (pt t) ⁻¹' {z : Two | 1 < z.1*z.2}) :=
    lintegral_map (measurable_measure_prodMk_left mS) pt_meas
  rw [k, setLIntegral_congr_fun measurableSet_Ioo e,
    ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_id]; norm_num
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 intervalIntegral.intervalIntegrable_id
  · exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ht.1.le

end SparseLaw.Slightly
