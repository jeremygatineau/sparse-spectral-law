module

public import SparseLaw.Slightly.Bounds
public import SparseLaw.Tree.Realization
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Two consequences of the size-bias identity

Let X be a stationary message with inputs U, V. The Poisson size-bias identity is E[(V-η) F(V)] = E[X' F(V +
X'/d)] with an independent message X'. It gives

* E[UV/(q+UV)] = η E X + E[X X'/(1 + X X'/d)] for two independent messages X, X' (`radial_cross`);
* E V^γ ≤ η^γ + d E X^γ for 0 < γ ≤ 1 (`rpow_input`). -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slightly
open Stationary PoissonMoments PoissonLaw

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℝ≥0} {q η : ℝ}
    {p : Inputs Ω}
local notation "E" => ENNReal.ofReal

/-- **The radial mean in terms of two independent messages.** -/
theorem radial_cross (h : Law μ d q η p) (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) : ∫ i, p.R q i ∂μ =
    η * ∫ i, p.X q i ∂μ + ∫ z, z.1*z.2/(1 + z.1*z.2/d) ∂(μ.map (p.X q)).prod (μ.map (p.X q)) := by
  have mX := (h.children 0).aemeasurable_snd
  have mU := h.copies.aemeasurable_fst
  have mV := h.copies.aemeasurable_snd
  have F := h.fixed
  let a : RealLaw := ⟨μ.map (p.X q), inferInstance⟩
  have n : ∀ᵐ x ∂a.law, 0 ≤ x := F.nonneg
  have eV : μ.map p.V = (mixture d η a).law := h.mix.map_eq h.measurable h.iid h.children inferInstance
  have hb : ∀ᵐ v ∂(mixture d η a).law, η ≤ v := by
    rw [← eV, ae_map_iff mV measurableSet_Ici]
    exact (h.toStep.ge h.nonneg).mono fun i k => k.2
  have B := balance (a := a) (b := mixture d η a) (c := a) hd he hq n hb F.equation
  have l1 : ∫⁻ z, crossTerm q z ∂(mixture d η a).law.prod (mixture d η a).law = E (∫ i, p.R q i ∂μ) := by
    have e := h.pair hd hq he F
    have m : Measurable (crossTerm q) := by unfold crossTerm message; fun_prop
    rw [show (mixture d η a).law.prod (mixture d η a).law = _ from e.symm,
        lintegral_map' m.aemeasurable (mU.prodMk mV),
      ofReal_integral_eq_lintegral_ofReal]
    · refine lintegral_congr fun i => ?_
      rw [crossTerm, message, Inputs.R, mul_div_assoc]
    · refine .of_bound ((mU.mul mV).div (aemeasurable_const.add (mU.mul mV))).aestronglyMeasurable 1 ?_
      filter_upwards [h.positive he] with i ⟨u, v⟩
      rw [Inputs.R, Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    · filter_upwards [h.positive he] with i ⟨u, v⟩
      change 0 ≤ p.R q i
      rw [Inputs.R]; positivity
  have ix : Integrable (p.X q) μ := by simpa using h.power hq he 1
  have l2 : ∫⁻ x, E x ∂a.law = E (∫ i, p.X q i ∂μ) := by
    rw [show a.law = μ.map (p.X q) from rfl, lintegral_map' (by fun_prop) mX,
        ofReal_integral_eq_lintegral_ofReal ix h.nonneg]
  have np : ∀ᵐ z ∂a.law.prod a.law, 0 ≤ z.1 ∧ 0 ≤ z.2 :=
    (Measure.quasiMeasurePreserving_fst.ae n).and (Measure.quasiMeasurePreserving_snd.ae n)
  have mG : Measurable fun z : ℝ × ℝ => z.1*z.2/(1 + z.1*z.2/(d:ℝ)) := by fun_prop
  have n3 : 0 ≤ᵐ[a.law.prod a.law] fun z : ℝ × ℝ => z.1*z.2/(1 + z.1*z.2/(d:ℝ)) := np.mono fun z ⟨a, b⟩ => by
    change 0 ≤ z.1*z.2/(1 + z.1*z.2/(d:ℝ)); positivity
  have i3 : Integrable (fun z : ℝ × ℝ => z.1*z.2/(1 + z.1*z.2/(d:ℝ))) (a.law.prod a.law) := by
    refine .of_bound mG.aestronglyMeasurable (d:ℝ) (np.mono fun z ⟨a, b⟩ => ?_)
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have : (d:ℝ)*(1 + z.1*z.2/(d:ℝ)) = d + z.1*z.2 := by field_simp
    linarith
  have l3 : correction d a a = E (∫ z, z.1*z.2/(1 + z.1*z.2/(d:ℝ)) ∂a.law.prod a.law) := by
    rw [correction, ofReal_integral_eq_lintegral_ofReal i3 n3]
  have m0 : 0 ≤ ∫ i, p.X q i ∂μ := integral_nonneg_of_ae h.nonneg
  have c0 := integral_nonneg_of_ae n3
  rw [l1, l2, l3, ← ENNReal.ofReal_mul he.le, ← ENNReal.ofReal_add (by positivity) c0] at B
  exact (ENNReal.ofReal_eq_ofReal_iff (h.radial hd hq he).1 (by positivity)).1 B

/-- **A small moment of an input.** -/
theorem rpow_input_sharp (h : Law μ d q η p) (hd : 0 < (d:ℝ)) (he : 0 < η) {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1)
    (iX : Integrable (fun i => p.X q i^γ) μ) : Integrable (fun i => p.V i^γ) μ ∧
      ∫ i, p.V i^γ ∂μ ≤ η^γ + (d:ℝ)^(1-γ) * ∫ i, p.X q i^γ ∂μ := by
  have mX := (h.children 0).aemeasurable_snd
  have mV := h.copies.aemeasurable_snd
  let a : RealLaw := ⟨μ.map (p.X q), inferInstance⟩
  have n : ∀ᵐ x ∂a.law, 0 ≤ x := h.fixed.nonneg
  have eV : μ.map p.V = (mixture d η a).law := h.mix.map_eq h.measurable h.iid h.children inferInstance
  have ge : ∀ᵐ i ∂μ, η ≤ p.V i := (h.toStep.ge h.nonneg).mono fun i k => k.2
  have M := mecke d η a hd n (F := fun u => E (u^(γ-1))) (by fun_prop)
  have mg : Measurable (fun z : ℝ × ℝ => E z.2 * E ((z.1 + z.2/d)^(γ-1))) := by fun_prop
  rw [← eV, lintegral_map' (by fun_prop) mV, lintegral_map' mg.lintegral_prod_right'.aemeasurable mV] at M
  have B : ∫⁻ i, E (p.V i^γ) ∂μ ≤ E (η^γ + (d:ℝ)^(1-γ) * ∫ i, p.X q i^γ ∂μ) := by
    calc ∫⁻ i, E (p.V i^γ) ∂μ ≤ ∫⁻ i, (E (η^γ) + E (p.V i - η) * E (p.V i^(γ-1))) ∂μ := by
          refine lintegral_mono_ae (ge.mono fun i hi => ?_)
          have v := he.trans_le hi
          rw [← ENNReal.ofReal_mul (sub_nonneg.2 hi),
              ← ENNReal.ofReal_add (by positivity) (mul_nonneg (sub_nonneg.2 hi) (by positivity))]
          refine ENNReal.ofReal_le_ofReal ?_
          have e {y : ℝ} (hy : 0 < y) : y^γ = y * y^(γ-1) := by
              rw [← Real.rpow_one_add' hy.le (by linarith)]; congr 1; ring
          have := Real.rpow_le_rpow_of_nonpos he hi (by linarith : γ - 1 ≤ 0)
          rw [e he, e v]
          nlinarith
      _ = E (η^γ) + ∫⁻ i, E (p.V i - η) * E (p.V i^(γ-1)) ∂μ := by
          rw [lintegral_add_left measurable_const]; simp
      _ ≤ E (η^γ) + ∫⁻ _, E ((d:ℝ)^(1-γ) * ∫ i, p.X q i^γ ∂μ) ∂μ := by
          rw [M]
          refine add_le_add le_rfl ?_
          refine lintegral_mono_ae (ge.mono fun i hi => ?_)
          have v := he.trans_le hi
          have nX : 0 ≤ᵐ[μ] fun j => (d:ℝ)^(1-γ) * p.X q j^γ :=
              h.nonneg.mono fun j hj => mul_nonneg (Real.rpow_nonneg hd.le _) (Real.rpow_nonneg hj _)
          rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (iX.const_mul _) nX]
          change ∫⁻ y, E y * E ((p.V i + y/d)^(γ-1)) ∂μ.map (p.X q) ≤ _
          rw [lintegral_map' (by fun_prop) mX]
          refine lintegral_mono_ae (h.nonneg.mono fun j hj => ?_)
          rw [← ENNReal.ofReal_mul hj]
          refine ENNReal.ofReal_le_ofReal ?_
          rcases eq_or_lt_of_le hj with e | x0
          · rw [← e, zero_mul]; positivity
          have a1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < p.X q j/d)
              (by linarith : p.X q j/d ≤ p.V i + p.X q j/d)
            (by linarith : γ - 1 ≤ 0)
          refine (mul_le_mul_of_nonneg_left a1 hj).trans (le_of_eq ?_)
          · rw [Real.div_rpow hj hd.le, show 1 - γ = -(γ-1) by ring, Real.rpow_neg hd.le,
              show p.X q j^γ = p.X q j * p.X q j^(γ-1) by rw
                  [← Real.rpow_one_add' hj (by linarith)]; congr 1; ring]
            field_simp
      _ = E (η^γ + (d:ℝ)^(1-γ) * ∫ i, p.X q i^γ ∂μ) := by
          rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_add (by positivity)
            (mul_nonneg (Real.rpow_nonneg hd.le _) (integral_nonneg_of_ae (h.nonneg.mono fun j hj => Real.rpow_nonneg hj _)))]
  have nV : 0 ≤ᵐ[μ] fun i => p.V i^γ := ge.mono fun i hi => Real.rpow_nonneg (he.le.trans hi) _
  have I : Integrable (fun i => p.V i^γ) μ :=
    ⟨(mV.pow_const γ).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal nV).2 (B.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨I, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal I nV] at B
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg hd.le _)
    (integral_nonneg_of_ae (h.nonneg.mono fun j hj => Real.rpow_nonneg hj _))))).1 B

/-- **A small moment of an input.** -/
theorem rpow_input (h : Law μ d q η p) (hd : 0 < (d:ℝ)) (he : 0 < η) {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1)
    (hd1 : 1 ≤ (d:ℝ)) (iX : Integrable (fun i => p.X q i^γ) μ) : Integrable (fun i => p.V i^γ) μ ∧
      ∫ i, p.V i^γ ∂μ ≤ η^γ + d * ∫ i, p.X q i^γ ∂μ := by
  obtain ⟨i,e⟩ := rpow_input_sharp h hd he h0 h1 iX
  refine ⟨i,e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
    (integral_nonneg_of_ae (h.nonneg.mono fun _ j => Real.rpow_nonneg j _))))⟩
  calc (d:ℝ)^(1-γ) ≤ (d:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
    _ = d := Real.rpow_one _

end SparseLaw.Slightly
