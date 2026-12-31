module

public import SparseLaw.Slightly.Escape
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

@[expose] public section


/-! # Relations between the moments of sums

For finite measures m, m' on [1,∞) with masses p, q, let A = E x^γ, B = E y^γ. Then

  E(x+y)^γ + E h(x,y)^γ ≤ (1+γ²)(q A + p B),   2^γ p A ≤ E(x+x')^γ,
  q² E(x+x')^γ + p² E(y+y')^γ ≤ 2 p q E(x+y)^γ.

Together with the balance, they exclude large moments when p is close to 1/3 (`no_large`, next file). -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly

variable {γ : ℝ} {m m' : Measure ℝ≥0∞} [IsFiniteMeasure m] [IsFiniteMeasure m']

omit [IsFiniteMeasure m] [IsFiniteMeasure m'] in
private lemma ae_pair {P : ℝ≥0∞ → Prop} (h : ∀ᵐ X ∂m, P X) (h' : ∀ᵐ X ∂m',
    P X) : ∀ᵐ z ∂m.prod m', P z.1 ∧ P z.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
      Measure.quasiMeasurePreserving_snd.ae h'] with z a b using ⟨a, b⟩

/-- Sum and parallel sum. -/
theorem sum_par (h0 : 0 < γ) (h1 : γ ≤ 1) (h : ∀ᵐ X ∂m, X ≠ 0 ∧ X ≠ ∞) (h' : ∀ᵐ X ∂m', X ≠ 0 ∧ X ≠ ∞) :
    ps γ m m' + ph γ m m' ≤ ENNReal.ofReal (1+γ^2) * (m' univ * pw γ m + m univ * pw γ m') := by
  have m1 : Measurable fun z : ℝ≥0∞ × ℝ≥0∞ => (z.1 + z.2)^γ := add_meas.pow_const γ
  have m2 : Measurable fun z : ℝ≥0∞ × ℝ≥0∞ => z.1^γ := measurable_fst.pow_const γ
  have m3 : Measurable fun z : ℝ≥0∞ × ℝ≥0∞ => z.1^γ + z.2^γ := m2.add (measurable_snd.pow_const γ)
  rw [ps, ph, ← lintegral_add_left m1, ← fst_int (m := m) (m' := m'), ← snd_int (m := m) (m' := m'),
      ← lintegral_add_left m2,
    ← lintegral_const_mul _ m3]
  refine lintegral_mono_ae ((ae_pair h h').mono fun z ⟨⟨a, a'⟩, b, b'⟩ => ?_)
  obtain ⟨X, Y⟩ := z
  simp only at a a' b b' ⊢
  have x0 := ENNReal.toReal_pos a a'
  have y0 := ENNReal.toReal_pos b b'
  rw [← ENNReal.ofReal_toReal a', ← ENNReal.ofReal_toReal b']
  set x := X.toReal
  set y := Y.toReal
  have P := power_sum h0 h1 x0 y0
  have e : (x⁻¹ + y⁻¹)⁻¹ = x*y/(x+y) := by field_simp; ring
  rw [← ENNReal.ofReal_inv_of_pos x0, ← ENNReal.ofReal_inv_of_pos y0, ← ENNReal.ofReal_add x0.le y0.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity), e,
    ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos
        (by positivity), ENNReal.ofReal_rpow_of_pos x0,
    ENNReal.ofReal_rpow_of_pos y0, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal P

omit [IsFiniteMeasure m'] in
/-- Concavity of the power function. -/
theorem sum_same (h0 : 0 < γ) (h1 : γ ≤ 1) (h : ∀ᵐ X ∂m, X ≠ 0 ∧ X ≠ ∞) :
    ENNReal.ofReal (2^γ) * (m univ * pw γ m) ≤ ps γ m m := by
  have m2 : Measurable fun z : ℝ≥0∞ × ℝ≥0∞ => z.1^γ := measurable_fst.pow_const γ
  have m3 : Measurable fun z : ℝ≥0∞ × ℝ≥0∞ => z.1^γ + z.2^γ := m2.add (measurable_snd.pow_const γ)
  have e : ENNReal.ofReal (2^γ) * (m univ * pw γ m) = ENNReal.ofReal (2^γ/2) * ∫⁻ z,
      (z.1^γ + z.2^γ) ∂m.prod m := by
    rw [lintegral_add_left m2, fst_int, snd_int, ← two_mul, ← mul_assoc _ 2,
        show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    simp
  rw [e, ps, ← lintegral_const_mul _ m3]
  refine lintegral_mono_ae ((ae_pair h h).mono fun z ⟨⟨a, a'⟩, b, b'⟩ => ?_)
  obtain ⟨X, Y⟩ := z
  simp only at a a' b b' ⊢
  have x0 := ENNReal.toReal_pos a a'
  have y0 := ENNReal.toReal_pos b b'
  rw [← ENNReal.ofReal_toReal a', ← ENNReal.ofReal_toReal b']
  set x := X.toReal
  set y := Y.toReal
  rw [← ENNReal.ofReal_add x0.le y0.le, ENNReal.ofReal_rpow_of_pos x0, ENNReal.ofReal_rpow_of_pos y0,
    ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have C := (Real.concaveOn_rpow h0.le h1).2 (show x ∈ Ici 0 from x0.le) (show y ∈ Ici 0 from y0.le)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at C
  rw [show 1/2*x + 1/2*y = (x+y)/2 by ring, Real.div_rpow (by positivity) zero_le_two] at C
  have t : (0:ℝ) < 2^γ := by positivity
  rw [le_div_iff₀ t] at C
  linarith

/-- Negative type for measures that are not normalized. -/
theorem negative (hγ : γ ∈ Ioo (0:ℝ) 1) (h : m {∞} = 0) (h' : m' {∞} = 0) (p : m univ ≠ 0) (q : m' univ ≠ 0) :
    m' univ^2 * ps γ m m + m univ^2 * ps γ m' m' ≤ 2 * (m univ * m' univ) * ps γ m m' := by
  have pr (a : Measure ℝ≥0∞) [IsFiniteMeasure a] (ha : a univ ≠ 0) : IsProbabilityMeasure ((a univ)⁻¹ • a) :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel ha (measure_ne_top _ _)]⟩
  have := pr m p
  have := pr m' q
  have N := negative_type (m₁ := (m univ)⁻¹ • m) (m₂ := (m' univ)⁻¹ • m') hγ (by simp [h]) (by simp [h'])
  have p' := measure_ne_top m univ
  have q' := measure_ne_top m' univ
  have e (a b : Measure ℝ≥0∞) [IsFiniteMeasure a] [IsFiniteMeasure b] (ha : a univ ≠ 0) (hb : b univ ≠ 0) :
      ∫⁻ z, (z.1 + z.2)^γ ∂((a univ)⁻¹ • a).prod ((b univ)⁻¹ • b) = (a univ)⁻¹ * (b univ)⁻¹ * ps γ a b := by
    have : IsFiniteMeasure ((b univ)⁻¹ • b) := by have := pr b hb; infer_instance
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, lintegral_smul_measure, smul_eq_mul, ps]
  rw [e m m p p, e m' m' q q, e m m' p q] at N
  have P := ENNReal.mul_inv_cancel p p'
  have Q := ENNReal.mul_inv_cancel q q'
  set a := m univ
  set b := m' univ
  calc b^2 * ps γ m m + a^2 * ps γ m' m' = (a*a⁻¹)^2 * (b^2 * ps γ m m) + (b*b⁻¹)^2 * (a^2 * ps γ m' m') := by
          rw [P, Q]; ring
    _ = a^2 * b^2 * (a⁻¹ * a⁻¹ * ps γ m m + b⁻¹ * b⁻¹ * ps γ m' m') := by ring
    _ ≤ a^2 * b^2 * (2 * (a⁻¹ * b⁻¹ * ps γ m m')) := by gcongr
    _ = (a*a⁻¹) * (b*b⁻¹) * (2 * (a * b) * ps γ m m') := by ring
    _ = _ := by rw [P, Q]; ring

end SparseLaw.Slightly
