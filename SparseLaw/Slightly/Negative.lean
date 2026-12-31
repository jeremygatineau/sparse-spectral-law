module

public import SparseLaw.Slightly.Fixed
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation

@[expose] public section


/-! # Two inequalities for a small power

Let 0 < γ < 1.

* The kernel (x+y)^γ is of negative type: for laws m₁ and m₂ on (0,∞), with independent variables,
  E(X₁+X₁')^γ + E(X₂+X₂')^γ ≤ 2 E(X₁+X₂)^γ (`negative_type`). Indeed t^γ is a mixture of t/(λ+t) over λ > 0,
  and
  1 - t/(λ+t) is a mixture of exponential functions of t.
* With the parallel sum h = xy/(x+y) one has (x+y)^γ + h^γ ≤ (1+γ²)(x^γ+y^γ) (`power_sum`). For γ → 0 this is
  max + min = sum. -/
open MeasureTheory Filter Topology Set Real
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly

variable {γ t : ℝ}

/-- The parallel sum and the sum. -/
theorem power_sum (h0 : 0 < γ) (h1 : γ ≤ 1) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x+y)^γ + (x*y/(x+y))^γ ≤ (1+γ^2) * (x^γ + y^γ) := by
  wlog hxy : y ≤ x generalizing x y
  · have := this hy hx (by linarith)
    rwa [add_comm y x, mul_comm y x, add_comm (y^γ)] at this
  have s0 : 0 < x+y := by positivity
  -- in units of x
  have b1 : (x+y)^γ ≤ x^γ * (1 + γ*(y/x)) := by
    rw [show x+y = x*(1+y/x) by field_simp, mul_rpow hx.le (by positivity)]
    exact mul_le_mul_of_nonneg_left
        (rpow_one_add_le_one_add_mul_self (by linarith [div_pos hy hx]) h0.le h1) (by positivity)
  have b2 : 1 - (y/(x+y))^γ ≤ γ*(x/y) := by
    have a : γ * log (y/(x+y)) + 1 ≤ (y/(x+y))^γ := by
      rw [rpow_def_of_pos (by positivity), mul_comm (log _)]; exact add_one_le_exp _
    have l : -(x/y) ≤ log (y/(x+y)) := by
      have := log_le_sub_one_of_pos (show 0 < (x+y)/y by positivity)
      rw [show (x+y)/y - 1 = x/y by field_simp; ring, ← neg_le_neg_iff, ← log_inv, inv_div] at this
      exact this
    nlinarith
  have p1 : 0 ≤ (x+y)^γ - x^γ := sub_nonneg.2 (rpow_le_rpow hx.le (by linarith) h0.le)
  have p2 : 0 ≤ 1 - (y/(x+y))^γ :=
      sub_nonneg.2 (rpow_le_one (by positivity) (div_le_one_of_le₀ (by linarith) s0.le) h0.le)
  have e1 : (x*y/(x+y))^γ = x^γ * (y/(x+y))^γ := by rw [← mul_rpow hx.le (by positivity)]; ring_nf
  have e2 : y^γ = (x+y)^γ * (y/(x+y))^γ := by rw [← mul_rpow s0.le (by positivity)]; congr 1; field_simp
  have P : ((x+y)^γ - x^γ) * (1 - (y/(x+y))^γ) ≤ γ^2 * x^γ := by
    calc _ ≤ (x^γ * (γ*(y/x))) * (γ*(x/y)) := mul_le_mul (by linarith) b2 p2 (by positivity)
      _ = γ^2 * x^γ := by field_simp
  have y0 : 0 ≤ y^γ := by positivity
  have : (x+y)^γ + (x*y/(x+y))^γ = x^γ + y^γ + ((x+y)^γ - x^γ) * (1 - (y/(x+y))^γ) := by rw [e1, e2]; ring
  rw [this]
  nlinarith [sq_nonneg γ]

/-- The power function as a mixture of X/(X+λ). -/
lemma mixture (hγ : γ ∈ Ioo (0:ℝ) 1) : ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ ∀ X : ℝ≥0∞, X ≠ ∞ →
    ∫⁻ l in Ioi (0:ℝ), ENNReal.ofReal (l^(γ-1) * RR l X) = X^γ * C := by
  refine ⟨ENNReal.ofReal (∫ t in Ioi 0, rpowIntegrand₀₁ γ t 1),
      by simpa using integral_rpowIntegrand₀₁_one_pos hγ,
    ENNReal.ofReal_ne_top, fun X hX => ?_⟩
  have x0 : 0 ≤ X.toReal := ENNReal.toReal_nonneg
  have e : ∀ l ∈ Ioi (0:ℝ), ENNReal.ofReal (l^(γ-1) * RR l X) = ENNReal.ofReal
      (rpowIntegrand₀₁ γ l X.toReal) := fun l hl => by
    have l0 : 0 < l := hl
    rw [RR, lift_of _ _ hX, Rt, rpowIntegrand₀₁, rpow_sub_one l0.ne']
    congr 1
    field_simp
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi e,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_rpowIntegrand₀₁_Ioi hγ x0)
    ((ae_restrict_mem measurableSet_Ioi).mono fun l hl => rpowIntegrand₀₁_nonneg hγ.1 (le_of_lt hl) x0),
    integral_rpowIntegrand₀₁_eq_rpow_mul_const hγ x0, ENNReal.ofReal_mul
        (by positivity), ← ENNReal.ofReal_rpow_of_nonneg x0 hγ.1.le,
    ENNReal.ofReal_toReal hX]

variable {m₁ m₂ : Measure ℝ≥0∞} [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]

lemma RR_meas {α : Type*} [MeasurableSpace α] {f : α → ℝ} {g : α → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) :
    Measurable fun a => RR (f a) (g a) :=
  Measurable.ite (hg (measurableSet_singleton ∞)) measurable_const
      (hg.ennreal_toReal.div (hg.ennreal_toReal.add hf))

private lemma RR_mean (a : Measure (ℝ≥0∞ × ℝ≥0∞)) [SFinite a] : Measurable fun l : ℝ => ∫ z, RR l
    (z.1 + z.2) ∂a := by
  have : Measurable fun w : ℝ × (ℝ≥0∞ × ℝ≥0∞) => RR w.1 (w.2.1 + w.2.2) :=
    RR_meas measurable_fst (add_meas.comp measurable_snd)
  exact this.stronglyMeasurable.integral_prod_right.measurable

/-- One value of λ. -/
private lemma one_scale (ht : 0 < t) : ∫ z, RR t (z.1 + z.2) ∂m₁.prod m₁ + ∫ z, RR t (z.1 + z.2) ∂m₂.prod m₂ ≤
    2 * ∫ z, RR t (z.1 + z.2) ∂m₁.prod m₂ := by
  have key (a b : Measure ℝ≥0∞) [IsProbabilityMeasure a] [IsProbabilityMeasure b] : ∫ z, RR t
      (z.1 + z.2) ∂a.prod b =
      1 - ∫ s, (∫ X, ee (s/t) X ∂a) * ∫ Y, ee (s/t) Y ∂b ∂expo := by
    have m : Measurable fun z : ℝ × ℝ≥0∞ => ee (z.1/t) z.2 :=
        ee_meas (measurable_fst.div_const t) measurable_snd
    have bd : ∀ s : ℝ, 0 < s → ∀ X, |ee (s/t) X| ≤ 1 := fun s hs X => by
      rw [abs_of_nonneg (ee_mem (by positivity) _).1]; exact (ee_mem (by positivity) _).2
    rw [expo_swap (f := fun s X => ee (s/t) X) (g := fun s X => ee (s/t) X) m m bd bd]
    simp only [← ee_add, expo_ee ht]
    rw [integral_sub (integrable_const _) (RR_int add_meas ht)]
    simp
  let u (a : Measure ℝ≥0∞) (s : ℝ) : ℝ := ∫ X, ee (s/t) X ∂a
  have mu (a : Measure ℝ≥0∞) [IsProbabilityMeasure a] : Measurable (u a) :=
    (StronglyMeasurable.integral_prod_right (f := fun s X => ee (s/t) X)
      (ee_meas (measurable_fst.div_const t) measurable_snd).stronglyMeasurable).measurable
  have bu (a : Measure ℝ≥0∞) [IsProbabilityMeasure a] : ∀ᵐ s ∂expo, |u a s| ≤ 1 := by
    filter_upwards [expo_pos] with s hs
    have p : 0 ≤ s/t := by positivity
    have := norm_integral_le_of_norm_le_const (μ := a) (f := ee (s/t)) (C := 1) (.of_forall fun X => by
      rw [Real.norm_of_nonneg (ee_mem p X).1]; exact (ee_mem p X).2)
    rwa [probReal_univ, mul_one] at this
  have i (a b : Measure ℝ≥0∞) [IsProbabilityMeasure a] [IsProbabilityMeasure b] : Integrable
      (fun s => u a s * u b s) expo := by
    refine .of_bound ((mu a).mul (mu b)).aestronglyMeasurable 1 ?_
    filter_upwards [bu a, bu b] with s x y
    rw [norm_mul]
    exact (mul_le_mul x y (abs_nonneg _) zero_le_one).trans (mul_one _).le
  have sq : 0 ≤ ∫ s, (u m₁ s - u m₂ s)^2 ∂expo := integral_nonneg fun s => sq_nonneg _
  have e : (fun s => (u m₁ s - u m₂ s)^2) = fun s => (u m₁ s * u m₁ s + u m₂ s * u m₂ s) - 2*(u m₁ s *
      u m₂ s) := by
    funext s; ring
  have i1 : Integrable (fun s => u m₁ s * u m₁ s + u m₂ s * u m₂ s) expo := (i m₁ m₁).add (i m₂ m₂)
  rw [e, integral_sub i1 ((i m₁ m₂).const_mul 2), integral_add (i m₁ m₁) (i m₂ m₂), integral_const_mul] at sq
  rw [key m₁ m₁, key m₂ m₂, key m₁ m₂]
  change (1 - ∫ s, u m₁ s * u m₁ s ∂expo) + (1 - ∫ s, u m₂ s * u m₂ s ∂expo) ≤ 2*(1 - ∫ s,
      u m₁ s * u m₂ s ∂expo)
  linarith

/-- **Negative type.** -/
theorem negative_type (hγ : γ ∈ Ioo (0:ℝ) 1) (h₁ : m₁ {∞} = 0) (h₂ : m₂ {∞} = 0) :
    ∫⁻ z, (z.1 + z.2)^γ ∂m₁.prod m₁ + ∫⁻ z, (z.1 + z.2)^γ ∂m₂.prod m₂ ≤ 2 * ∫⁻ z,
        (z.1 + z.2)^γ ∂m₁.prod m₂ := by
  obtain ⟨C, C0, C1, hC⟩ := mixture hγ
  have key (a b : Measure ℝ≥0∞) [IsProbabilityMeasure a] [IsProbabilityMeasure b] (ha : a {∞} = 0)
      (hb : b {∞} = 0) :
      (∫⁻ z, (z.1 + z.2)^γ ∂a.prod b) * C =
        ∫⁻ l in Ioi (0:ℝ), ENNReal.ofReal (l^(γ-1) * ∫ z, RR l (z.1 + z.2) ∂a.prod b) := by
    have m : Measurable fun z : ℝ≥0∞ × ℝ≥0∞ => (z.1 + z.2)^γ := add_meas.pow_const _
    have fa : ∀ᵐ X ∂a, X ≠ ∞ := by simpa [ae_iff] using ha
    have fb : ∀ᵐ X ∂b, X ≠ ∞ := by simpa [ae_iff] using hb
    have f1 : ∀ᵐ z ∂a.prod b, z.1 ≠ ∞ := Measure.quasiMeasurePreserving_fst.ae fa
    have f2 : ∀ᵐ z ∂a.prod b, z.2 ≠ ∞ := Measure.quasiMeasurePreserving_snd.ae fb
    rw [← lintegral_mul_const _ m]
    have e : ∫⁻ z, (z.1 + z.2)^γ * C ∂a.prod b = ∫⁻ z, (∫⁻ l in Ioi (0:ℝ),
        ENNReal.ofReal (l^(γ-1) * RR l (z.1 + z.2))) ∂a.prod b := by
      refine lintegral_congr_ae ?_
      filter_upwards [f1, f2] with z x y
      exact (hC _ (ENNReal.add_ne_top.2 ⟨x, y⟩)).symm
    rw [e, lintegral_lintegral_swap]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun l (hl : 0 < l) => ?_
      rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((RR_int add_meas hl).const_mul _)
        (.of_forall fun z => mul_nonneg (by positivity) (RR_mem hl _).1)]
    · have : Measurable fun w : (ℝ≥0∞ × ℝ≥0∞) × ℝ => RR w.2 (w.1.1 + w.1.2) :=
        RR_meas measurable_snd (add_meas.comp measurable_fst)
      exact ((measurable_snd.pow_const _).mul this).ennreal_ofReal.aemeasurable
  have mI (a b : Measure ℝ≥0∞) [IsProbabilityMeasure a] [IsProbabilityMeasure b] :
      Measurable fun l : ℝ => ENNReal.ofReal (l^(γ-1) * ∫ z, RR l (z.1 + z.2) ∂a.prod b) := by
    exact ((measurable_id.pow_const _).mul (RR_mean _)).ennreal_ofReal
  refine (ENNReal.mul_le_mul_iff_left C0 C1).1 ?_
  rw [add_mul, mul_assoc, key _ _ h₁ h₁, key _ _ h₂ h₂, key _ _ h₁ h₂, ← lintegral_add_left (mI _ _),
      ← lintegral_const_mul _ (mI _ _)]
  refine setLIntegral_mono ((mI _ _).const_mul _) fun l (hl : 0 < l) => ?_
  have p : 0 ≤ l^(γ-1) := by positivity
  have n (a b : Measure ℝ≥0∞) : 0 ≤ ∫ z, RR l (z.1 + z.2) ∂a.prod b :=
      integral_nonneg fun z => (RR_mem hl _).1
  rw [← ENNReal.ofReal_add (mul_nonneg p (n _ _)) (mul_nonneg p (n _ _)),
      show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (one_scale hl) p

end SparseLaw.Slightly
