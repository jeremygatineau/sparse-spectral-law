module

public import SparseLaw.Slightly.Compact
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section


/-! # Limit points of ε⁻¹ Law(X): existence

If ε⁻¹ E[X/(1+X)] is bounded below and ε⁻¹ E[1 - exp(-s X)] is bounded by C for every s and large k, then
along a subsequence ε⁻¹ E f(X) converges for all test functions f. The limit is the integral of f for a
finite measure ρ on (0,∞], of mass at most C (`extract`). -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly

/-- The weight on [0,∞]. -/
def W : ℝ≥0∞ → ℝ := lift wt 1

lemma W_cont : Continuous W := lift_cont wt_cont wt_top
lemma W_nonneg (x : ℝ≥0∞) : 0 ≤ W x := by
  by_cases h : x = ∞
  · simp [W, h]
  · rw [W, lift_of _ _ h, wt]; positivity
lemma W_le_one (x : ℝ≥0∞) : W x ≤ 1 := by
  by_cases h : x = ∞
  · simp [W, h]
  · rw [W, lift_of _ _ h, wt]; exact div_le_one_of_le₀ (by linarith) (by positivity)
lemma W_pos {x : ℝ≥0∞} (hx : x ≠ 0) : 0 < W x := by
  by_cases h : x = ∞
  · simp [W, h]
  · have := ENNReal.toReal_pos hx h
    rw [W, lift_of _ _ h, wt]; positivity

lemma int_cont {ρ : Measure ℝ≥0∞} [IsFiniteMeasure ρ] {g : ℝ≥0∞ → ℝ} (hg : Continuous g) : Integrable g ρ :=
  (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩).integrable ρ

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} [∀ k,
    IsProbabilityMeasure (μ k)]
  {X : ∀ k, Ω k → ℝ} {ε : ℕ → ℝ} {c C : ℝ}

/-- The law of a message on [0,∞]. -/
private def law (μ : ∀ k, Measure (Ω k)) (X : ∀ k, Ω k → ℝ) (k : ℕ) : Measure ℝ≥0∞ :=
  (μ k).map fun i => ENNReal.ofReal (X k i)

omit [∀ k, IsProbabilityMeasure (μ k)] in
private lemma law_int (mX : ∀ k, AEMeasurable (X k) (μ k)) (nn : ∀ k, ∀ᵐ i ∂μ k, 0 ≤ X k i) {f : ℝ → ℝ}
    {l : ℝ}
    (h : Continuous (lift f l)) (k : ℕ) : ∫ x, lift f l x ∂law μ X k = ∫ i, f (X k i) ∂μ k := by
  rw [law, integral_map (mX k).ennreal_ofReal h.aestronglyMeasurable]
  exact integral_congr_ae ((nn k).mono fun i hi => lift_real _ _ hi)

/-- The normalized measure W Law(X). -/
private def tilt (P : Measure ℝ≥0∞) : Measure ℝ≥0∞ :=
  (ENNReal.ofReal (∫ x, W x ∂P))⁻¹ • P.withDensity fun x => ENNReal.ofReal (W x)

private lemma tilt_prob {P : Measure ℝ≥0∞} [IsProbabilityMeasure P] (h : 0 < ∫ x, W x ∂P) :
    IsProbabilityMeasure (tilt P) := by
  constructor
  rw [tilt, smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (int_cont W_cont) (.of_forall W_nonneg), smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using h) ENNReal.ofReal_ne_top

private lemma tilt_int {P : Measure ℝ≥0∞} (h : 0 < ∫ x, W x ∂P) (g : ℝ≥0∞ → ℝ) :
    ∫ x, g x ∂tilt P = (∫ x, W x ∂P)⁻¹ * ∫ x, g x * W x ∂P := by
  rw [tilt, integral_smul_measure,
      integral_withDensity_eq_integral_toReal_smul W_cont.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top), ENNReal.toReal_inv, ENNReal.toReal_ofReal h.le, smul_eq_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (W_nonneg x), smul_eq_mul, mul_comm]

/-- **Compactness.** Along a subsequence ε⁻¹ Law(X) converges on (0,∞]. -/
theorem extract (mX : ∀ k, AEMeasurable (X k) (μ k)) (nn : ∀ k, ∀ᵐ i ∂μ k, 0 ≤ X k i) (he : ∀ k, 0 < ε k)
    (hc : 0 < c) (lo : ∀ k, c ≤ (ε k)⁻¹ * ∫ i, wt (X k i) ∂μ k)
    (up : ∀ s > 0, ∀ᶠ k in atTop, (ε k)⁻¹ * ∫ i, one_sub_exp s (X k i) ∂μ k ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ : Measure ℝ≥0∞, ρ {0} = 0 ∧ ρ univ ≤ ENNReal.ofReal C ∧ c ≤ ∫ x, W x ∂ρ ∧
      ∀ f l, Test f l → Tendsto (fun k => (ε (φ k))⁻¹ * ∫ i, f (X (φ k) i) ∂μ (φ k)) atTop
          (𝓝 (∫ x, lift f l x ∂ρ)) := by
  have pr k : IsProbabilityMeasure (law μ X k) :=
      (Measure.isProbabilityMeasure_map_iff (mX k).ennreal_ofReal).2 inferInstance
  have T k : ∫ x, W x ∂law μ X k = ∫ i, wt (X k i) ∂μ k := law_int mX nn W_cont k
  have T0 k : 0 < ∫ x, W x ∂law μ X k := by
    have := hc.trans_le (lo k)
    rw [T]
    exact pos_of_mul_pos_right this (inv_pos.2 (he k)).le
  let Q : ℕ → ProbabilityMeasure ℝ≥0∞ := fun k => ⟨tilt (law μ X k), tilt_prob (T0 k)⟩
  obtain ⟨R, a, ha, hR⟩ := CompactSpace.tendsto_subseq Q
  let m : ℕ → ℝ := fun k => (ε k)⁻¹ * ∫ i, wt (X k i) ∂μ k
  have mC : ∀ᶠ k in atTop, m k ∈ Icc c C := by
    filter_upwards [up 1 one_pos] with k hk
    refine ⟨lo k, le_trans (mul_le_mul_of_nonneg_left ?_ (inv_pos.2 (he k)).le) hk⟩
    rw [← T k, ← law_int mX nn (lift_cont (exp_test one_pos).1.cont (exp_test one_pos).1.top)]
    refine integral_mono (int_cont W_cont)
        (int_cont (lift_cont (exp_test one_pos).1.cont (exp_test one_pos).1.top)) fun x => ?_
    by_cases hx : x = ∞
    · simp [W, hx]
    · rw [W, lift_of _ _ hx, lift_of _ _ hx, wt, one_sub_exp, one_mul]
      set y := x.toReal
      have y0 : 0 ≤ y := ENNReal.toReal_nonneg
      have := Real.add_one_le_exp y
      have e : Real.exp (-y) ≤ 1/(y+1) := by
        rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by positivity) this
      have : y/(y+1) = 1 - 1/(y+1) := by field_simp; ring
      linarith
  obtain ⟨M, hM, b, hb, lM⟩ := isCompact_Icc.tendsto_subseq' (ha.tendsto_atTop.eventually mC).frequently
  have M0 : 0 < M := hc.trans_le hM.1
  -- convergence before the weight is removed
  have key {f : ℝ → ℝ} {l : ℝ} (hf : Test f l) {g : ℝ≥0∞ → ℝ} (hg : Continuous g) (gf : ∀ x,
      g x * lift wt 1 x = lift f l x) :
      Tendsto (fun k => (ε (a (b k)))⁻¹ * ∫ i, f (X (a (b k)) i) ∂μ (a (b k))) atTop
        (𝓝 (M * ∫ x, g x ∂(R : Measure ℝ≥0∞))) := by
    have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (hR.comp hb.tendsto_atTop)
      (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩)
    refine (lM.mul this).congr fun k => ?_
    change m (a (b k)) * ∫ x, g x ∂tilt (law μ X (a (b k))) = _
    rw [tilt_int (T0 _), ← law_int mX nn (lift_cont hf.cont hf.top)]
    simp only [m]
    rw [← T, integral_congr_ae (.of_forall gf : (fun x => g x * W x) =ᵐ[_] lift f l)]
    have := (T0 (a (b k))).ne'
    field_simp
  -- the exponential test functions
  have ex (s : ℝ) (hs : 0 < s) : ∃ g : ℝ≥0∞ → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x) ∧ g 0 = s ∧
      (∀ x, g x * W x = lift (one_sub_exp s) 1 x) ∧ M * ∫ x, g x ∂(R : Measure ℝ≥0∞) ≤ C := by
    obtain ⟨t, z⟩ := exp_test hs
    obtain ⟨g, cg, gf, g0⟩ := t.ratio
    have g0 := tendsto_nhds_unique g0 z
    refine ⟨g, cg, fun x => ?_, g0, gf, ?_⟩
    · by_cases hx : x = 0
      · rw [hx, g0]; exact hs.le
      · refine le_of_mul_le_mul_right ?_ (W_pos hx)
        rw [zero_mul]
        refine le_of_le_of_eq ?_ (gf x).symm
        by_cases h : x = ∞
        · simp [h]
        · rw [lift_of _ _ h, one_sub_exp, sub_nonneg, Real.exp_le_one_iff, neg_nonpos]; positivity
    · exact le_of_tendsto (key t cg gf) ((ha.comp hb).tendsto_atTop.eventually (up s hs))
  have R0 : (R : Measure ℝ≥0∞) {0} = 0 := by
    by_contra ne
    have p : 0 < (R : Measure ℝ≥0∞).real {0} := ENNReal.toReal_pos ne (measure_ne_top _ _)
    obtain ⟨g, cg, nn, g0, -, le⟩ := ex ((|C|+1)/(M * (R : Measure ℝ≥0∞).real {0})) (by positivity)
    have mk := mul_meas_ge_le_integral_of_nonneg (.of_forall nn) (int_cont (ρ := (R : Measure ℝ≥0∞)) cg) (g 0)
    have mo : (R : Measure ℝ≥0∞).real {0} ≤ (R : Measure ℝ≥0∞).real {x | g 0 ≤ g x} :=
        measureReal_mono (by simp)
    have := (mul_le_mul_of_nonneg_left mo (nn 0)).trans mk
    rw [g0] at this
    have := (mul_le_mul_of_nonneg_left this M0.le).trans le
    rw [show M * ((|C|+1)/(M * (R : Measure ℝ≥0∞).real {0}) * (R : Measure ℝ≥0∞).real {0}) =
        |C|+1 by field_simp] at this
    linarith [le_abs_self C]
  have R0' : ∀ᵐ x ∂(R : Measure ℝ≥0∞), x ≠ 0 := by simpa [ae_iff] using R0
  let v : ℝ≥0∞ → ℝ≥0∞ := fun x => (ENNReal.ofReal (W x))⁻¹
  have mv : Measurable v := W_cont.measurable.ennreal_ofReal.inv
  let ρ : Measure ℝ≥0∞ := ENNReal.ofReal M • (R : Measure ℝ≥0∞).withDensity v
  have ac : ρ ≪ (R : Measure ℝ≥0∞) :=
      (Measure.smul_absolutelyContinuous).trans (withDensity_absolutelyContinuous _ _)
  have i1 {f g : ℝ≥0∞ → ℝ} (hf : Measurable f) (hg : Continuous g) (g0 : ∀ x, 0 ≤ g x) (gf : ∀ x,
      g x * W x = f x) :
      ∫⁻ x, ENNReal.ofReal (f x) ∂ρ = ENNReal.ofReal (M * ∫ x, g x ∂(R : Measure ℝ≥0∞)) := by
    rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ mv hf.ennreal_ofReal,
        ENNReal.ofReal_mul M0.le,
      ofReal_integral_eq_lintegral_ofReal (int_cont hg) (.of_forall g0), smul_eq_mul]
    congr 1
    refine lintegral_congr_ae (R0'.mono fun x hx => ?_)
    simp only [Pi.mul_apply, v]
    rw [← gf, ENNReal.ofReal_mul (g0 x), mul_comm, mul_assoc, ENNReal.mul_inv_cancel (by simpa using W_pos hx)
      ENNReal.ofReal_ne_top, mul_one]
  have mass : ρ univ ≤ ENNReal.ofReal C := by
    have lim : ∀ᵐ x ∂ρ, liminf (fun n : ℕ => ENNReal.ofReal (lift (one_sub_exp (n+1)) 1 x)) atTop = 1 := by
      filter_upwards [ac.ae_le R0'] with x hx
      refine Tendsto.liminf_eq ?_
      rw [← ENNReal.ofReal_one]
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      by_cases h : x = ∞
      · simp [h]
      · simp only [lift_of _ _ h, one_sub_exp]
        have p := ENNReal.toReal_pos hx h
        have : Tendsto (fun n : ℕ => 1 - Real.exp (-(((n:ℝ)+1)*x.toReal))) atTop (𝓝 (1-0)) :=
          tendsto_const_nhds.sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp
            ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const p))
        rwa [sub_zero] at this
    calc ρ univ = ∫⁻ x, liminf (fun n : ℕ => ENNReal.ofReal (lift (one_sub_exp (n+1)) 1 x)) atTop ∂ρ := by
          rw [lintegral_congr_ae lim, lintegral_one]
      _ ≤ liminf (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (lift (one_sub_exp (n+1)) 1 x) ∂ρ) atTop :=
          lintegral_liminf_le fun n => (lift_cont (exp_test (by positivity)).1.cont
            (exp_test (by positivity)).1.top).measurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal C := by
          refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
          obtain ⟨n, hn⟩ := hb.exists
          obtain ⟨g, cg, nn, -, gf, le⟩ := ex (n+1) (by positivity)
          refine hn.trans ?_
          rw [i1 (lift_cont (exp_test (by positivity)).1.cont (exp_test (by positivity)).1.top).measurable
            cg nn gf]
          exact ENNReal.ofReal_le_ofReal le
  have : IsFiniteMeasure ρ := ⟨mass.trans_lt ENNReal.ofReal_lt_top⟩
  have i2 {f g : ℝ≥0∞ → ℝ} (gf : ∀ x, g x * W x = f x) : ∫ x, f x ∂ρ = M * ∫ x, g x ∂(R : Measure ℝ≥0∞) := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal M0.le, smul_eq_mul]
    congr 1
    rw [integral_withDensity_eq_integral_toReal_smul mv (R0'.mono fun x hx => by simpa [v] using W_pos hx)]
    refine integral_congr_ae (R0'.mono fun x hx => ?_)
    simp only [v, ENNReal.toReal_inv, ENNReal.toReal_ofReal (W_nonneg x), smul_eq_mul, ← gf]
    have := (W_pos hx).ne'
    field_simp
  refine ⟨a ∘ b, ha.comp hb, ρ, ac R0, mass, ?_, fun f l hf => ?_⟩
  · rw [i2 (g := fun _ => 1) fun x => one_mul _]; simpa using hM.1
  · obtain ⟨g, cg, gf, -⟩ := hf.ratio
    rw [i2 gf]
    exact key hf cg gf

end SparseLaw.Slightly
