module

public import SparseLaw.Slightly.Determine
public import SparseLaw.Slightly.Atoms
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The recursion for the limit law

Let c = x - 1. A law ν on (0,∞) is fixed if X has the law of exp(c S/3) X⁻, where S is exponential with mean
one and

  X⁻ = X₁ + X₂ with probability 1/3,   X⁻ = 1/(1/X₁ + X₂) with probability 2/3,

for independent X₁, X₂ with law ν. This is a branching recursion on the binary tree, with exponential edge
lengths. If ρ solves the limit equation and has mass 2 and no atom at infinity, then ρ/2 is fixed
(`fixed_of_solves`): both laws have the same means of X/(X+t). -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly

/-- The law of X⁻. -/
def mix (ν : Measure ℝ≥0∞) : Measure ℝ≥0∞ :=
  ENNReal.ofReal (1/3) • (ν.prod ν).map (fun z => z.1 + z.2) + ENNReal.ofReal (2/3) •
      (ν.prod ν).map fun z => har z.1 z.2

/-- The growth factor along an edge. -/
def grow (c s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (c/3*s))

/-- The fixed laws of the recursion. -/
structure Fixed (c : ℝ) (ν : Measure ℝ≥0∞) : Prop where
  prob : IsProbabilityMeasure ν
  zero : ν {0} = 0
  top : ν {∞} = 0
  eq : (expo.prod (mix ν)).map (fun z => grow c z.1 * z.2) = ν

variable {c t s : ℝ} {ν : Measure ℝ≥0∞} {X : ℝ≥0∞}

lemma add_meas : Measurable fun z : ℝ≥0∞ × ℝ≥0∞ => z.1 + z.2 := measurable_fst.add measurable_snd
lemma grow_meas : Measurable (grow c) :=
    (by fun_prop : Measurable fun s : ℝ => Real.exp (c/3*s)).ennreal_ofReal
lemma grow_ne_top : grow c s ≠ ∞ := ENNReal.ofReal_ne_top
lemma grow_ne_zero : grow c s ≠ 0 := by simpa [grow] using Real.exp_pos _
lemma step_meas : Measurable fun z : ℝ × ℝ≥0∞ => grow c z.1 * z.2 :=
    (grow_meas.comp measurable_fst).mul measurable_snd

instance [IsProbabilityMeasure ν] : IsProbabilityMeasure (mix ν) := by
  constructor
  rw [mix, add_apply, smul_apply, smul_apply, Measure.map_apply add_meas .univ,
      Measure.map_apply har_meas .univ,
    preimage_univ, preimage_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Integrals for the law of X⁻. -/
lemma mix_integral [IsFiniteMeasure ν] {f : ℝ≥0∞ → ℝ} (mf : Measurable f)
    (i1 : Integrable (fun z : ℝ≥0∞ × ℝ≥0∞ => f (z.1 + z.2)) (ν.prod ν))
    (i2 : Integrable (fun z : ℝ≥0∞ × ℝ≥0∞ => f (har z.1 z.2)) (ν.prod ν)) :
    ∫ X, f X ∂mix ν = 1/3 * ∫ z, f (z.1 + z.2) ∂ν.prod ν + 2/3 * ∫ z, f (har z.1 z.2) ∂ν.prod ν := by
  have j1 := (integrable_map_measure mf.aestronglyMeasurable add_meas.aemeasurable).2 i1
  have j2 := (integrable_map_measure mf.aestronglyMeasurable har_meas.aemeasurable).2 i2
  rw [mix, integral_add_measure (j1.smul_measure ENNReal.ofReal_ne_top) (j2.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_map add_meas.aemeasurable mf.aestronglyMeasurable,
    integral_map har_meas.aemeasurable mf.aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul]

/-- A factor in X is a factor in t. -/
lemma RR_scale (ht : 0 < t) : RR t (grow c s * X) = RR (t*Real.exp (-(c/3*s))) X := by
  have g : (grow c s).toReal = Real.exp (c/3*s) := ENNReal.toReal_ofReal (Real.exp_pos _).le
  by_cases h : X = ∞
  · rw [h, ENNReal.mul_top grow_ne_zero]; simp [RR]
  · have x0 : 0 ≤ X.toReal := ENNReal.toReal_nonneg
    have p := Real.exp_pos (c/3*s)
    rw [RR, RR, lift_of _ _ h, lift_of _ _ (ENNReal.mul_ne_top grow_ne_top h), Rt, Rt, ENNReal.toReal_mul, g,
        Real.exp_neg]
    field_simp

/-- **The limit law is fixed.** -/
theorem fixed_of_solves {ρ : Measure ℝ≥0∞} [IsFiniteMeasure ρ] (h : Solves c ρ) (h0 : ρ {0} = 0)
    (mass : ρ.real univ = 2) (top : ρ {∞} = 0) : ∃ ν, Fixed c ν ∧ ρ = ENNReal.ofReal 2 • ν := by
  let ν : Measure ℝ≥0∞ := ENNReal.ofReal (1/2) • ρ
  have e : ρ = ENNReal.ofReal 2 • ν := by
    rw [smul_smul, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have pr : IsProbabilityMeasure ν := ⟨by
    rw [smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal (measure_ne_top ρ univ),
      ← ENNReal.ofReal_mul (by norm_num), show (ρ univ).toReal = 2 from mass]
    norm_num⟩
  -- the equation for ν
  have E t (ht : 0 < t) : ∫ X, RR t X ∂mix ν = ∫ X, (RR t X - c/3 * DD t X) ∂ν := by
    have H := h t ht
    have pp : ρ.prod ρ = ENNReal.ofReal 4 • ν.prod ν := by
      rw [e, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [pp, mass, e] at H
    simp only [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 4)] at H
    rw [mix_integral (RR_cont ht).measurable (RR_int add_meas ht) (RR_int har_meas ht),
      integral_sub (int_cont (RR_cont ht)) ((int_cont (DD_cont ht)).const_mul _), integral_const_mul]
    linarith
  refine ⟨ν, ⟨pr, by simp [ν, h0], by simp [ν, top], ?_⟩, e⟩
  have : IsProbabilityMeasure ((expo.prod (mix ν)).map fun z => grow c z.1 * z.2) :=
    (Measure.isProbabilityMeasure_map_iff step_meas.aemeasurable).2 inferInstance
  refine ext_RR (fun t ht => ?_) (by simp)
  have p s : 0 < t*Real.exp (-(c/3*s)) := by positivity
  rw [integral_map step_meas.aemeasurable (RR_cont ht).aestronglyMeasurable,
      integral_prod _ (RR_int step_meas ht)]
  simp only [RR_scale ht, E _ (p _)]
  rw [integral_integral_swap]
  · simp only [average ht]
  · have R : Measurable fun z : ℝ × ℝ≥0∞ => RR (t*Real.exp (-(c/3*z.1))) z.2 := by
      simp only [← RR_scale ht]; exact (RR_cont ht).measurable.comp step_meas
    have D : Measurable fun z : ℝ × ℝ≥0∞ => DD (t*Real.exp (-(c/3*z.1))) z.2 := by
      simp only [DD_eq (p _)]; exact R.mul (R.const_sub 1)
    refine .of_bound (R.sub (D.const_mul _)).aestronglyMeasurable (1+|c/3|) (.of_forall fun z => ?_)
    obtain ⟨a, b⟩ := RR_mem (p z.1) z.2
    have d0 : |DD (t*Real.exp (-(c/3*z.1))) z.2| ≤ 1 := by
      rw [DD_eq (p _), abs_of_nonneg (mul_nonneg a (by linarith))]; nlinarith
    refine (norm_sub_le _ _).trans (add_le_add (by rwa [Real.norm_of_nonneg a]) ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) d0

end SparseLaw.Slightly
