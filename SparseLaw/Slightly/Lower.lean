module

public import SparseLaw.Slightly.Weak
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # A lower bound for a fixed law

For a fixed law ν with parameter c, E[X/(1+X)] ≥ min(1, 1+c)/4 (`mean_lower`). Let r(X) = X/(1+X) and m = E
r(X). Then r(X+Y) ≥ r(X) + r(Y) - 2 r(X) r(Y) and r(har X Y) ≥ r(X) (1 - r(Y)), so one step of the recursion
gives at least (4/3)(m - m²), up to the factor 1/(1 - min(c,0)/3) lost by the growth. Dividing by m gives
the bound. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly

variable {c : ℝ} {ν : Measure ℝ≥0∞} {νs : ℕ → Measure ℝ≥0∞} {cs : ℕ → ℝ}

section pointwise
variable {X Y : ℝ≥0∞}

private lemma RR_real {x : ℝ} (hx : 0 ≤ x) : RR 1 (ENNReal.ofReal x) = x/(x+1) := lift_real _ _ hx

private lemma RR_add : RR 1 X + RR 1 Y - 2*(RR 1 X * RR 1 Y) ≤ RR 1 (X + Y) := by
  obtain ⟨a, b⟩ := RR_mem one_pos X
  obtain ⟨a', b'⟩ := RR_mem one_pos Y
  by_cases h : X = ∞
  · simp only [h, RR, lift_top, top_add] at *; linarith
  by_cases h' : Y = ∞
  · simp only [h', RR, lift_top, add_top] at *; linarith
  have x0 : 0 ≤ X.toReal := ENNReal.toReal_nonneg
  have y0 : 0 ≤ Y.toReal := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal h, ← ENNReal.ofReal_toReal h', ← ENNReal.ofReal_add x0 y0, RR_real x0,
      RR_real y0, RR_real (by positivity)]
  set x := X.toReal
  set y := Y.toReal
  rw [← sub_nonneg]
  have : (x+y)/(x+y+1) - (x/(x+1) + y/(y+1) - 2*(x/(x+1)*(y/(y+1)))) = x*y*(x+y)/((x+y+1)*(x+1)*(y+1)) := by
      field_simp; ring
  rw [this]; positivity

private lemma RR_har : RR 1 X - RR 1 X * RR 1 Y ≤ RR 1 (har X Y) := by
  by_cases h0 : X = 0
  · simp [h0, har, RR, lift_of, Rt]
  by_cases h' : Y = ∞
  · simp [h', har, RR, lift_of, Rt]
  have y0 : 0 ≤ Y.toReal := ENNReal.toReal_nonneg
  by_cases h : X = ∞
  · by_cases y1 : Y = 0
    · simp [h, y1, har, RR, lift_of, Rt]
    have y2 := ENNReal.toReal_pos y1 h'
    rw [h, har, ENNReal.inv_top, zero_add, ← ENNReal.ofReal_toReal h', ← ENNReal.ofReal_inv_of_pos y2,
        RR_real y0, RR_real (by positivity),
      RR, lift_top]
    apply le_of_eq; field_simp; ring
  have x0 := ENNReal.toReal_pos h0 h
  rw [har, ← ENNReal.ofReal_toReal h, ← ENNReal.ofReal_toReal h', ← ENNReal.ofReal_inv_of_pos x0,
      ← ENNReal.ofReal_add (by positivity) y0,
    ← ENNReal.ofReal_inv_of_pos (by positivity), RR_real x0.le, RR_real y0, RR_real (by positivity)]
  set x := X.toReal
  set y := Y.toReal
  rw [← sub_nonneg]
  have : (x⁻¹+y)⁻¹/((x⁻¹+y)⁻¹+1) - (x/(x+1) - x/(x+1)*(y/(y+1))) = x^2*y^2*0 +
      x*y/((1+x*y+x)*(x+1)*(y+1)) := by field_simp; ring
  rw [this]; positivity

/-- The factor that a growth step costs at most. -/
private def cost (c s : ℝ) : ℝ := Real.exp (min c 0/3*s)

private lemma RR_grow {s : ℝ} (hs : 0 < s) : cost c s * RR 1 X ≤ RR 1 (grow c s * X) := by
  have le1 : cost c s ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith [min_le_right c 0]) hs.le)
  by_cases h : X = ∞
  · rw [h, ENNReal.mul_top grow_ne_zero]; simpa [RR] using le1
  have x0 : 0 ≤ X.toReal := ENNReal.toReal_nonneg
  have ge : cost c s ≤ Real.exp (c/3*s) := Real.exp_le_exp.2 (by gcongr; exact min_le_left _ _)
  have p : 0 < cost c s := Real.exp_pos _
  rw [grow, ← ENNReal.ofReal_toReal h, ← ENNReal.ofReal_mul (Real.exp_pos _).le, RR_real x0,
      RR_real (by positivity)]
  set x := X.toReal
  set g := Real.exp (c/3*s)
  have g0 : 0 < g := Real.exp_pos _
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have : cost c s * g ≤ g := mul_le_of_le_one_left g0.le le1
  nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg x0 x0), mul_le_mul_of_nonneg_right ge x0]

end pointwise

private lemma cost_mean : Integrable (cost c) expo ∧ ∫ s, cost c s ∂expo = 1/(1 - min c 0/3) := by
  have hκ : min c 0/3 < 1 := by linarith [min_le_right c 0]
  have e : (fun s : ℝ => Real.exp (-s) * cost c s) = fun s => Real.exp ((min c 0/3-1)*s) := by
    funext s; rw [cost, ← Real.exp_add]; congr 1; ring
  constructor
  · rw [expo_integrable, e]; exact integrableOn_exp_mul_Ioi (by linarith) 0
  · rw [expo_integral, e, integral_exp_mul_Ioi (by linarith), mul_zero, Real.exp_zero,
      ← neg_sub 1 (min c 0/3), neg_div_neg_eq]

/-- **A lower bound for a fixed law.** -/
theorem mean_lower (h : Fixed c ν) : min 1 (1+c)/4 ≤ ∫ X, RR 1 X ∂ν := by
  have := h.prob
  set m := ∫ X, RR 1 X ∂ν with hm
  have iR {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ≥0∞}
      (hg : Measurable g) :
      Integrable (fun a => RR 1 (g a)) μ := RR_int hg one_pos
  have pos : 0 < m := by
    refine (integral_pos_iff_support_of_nonneg (fun X => (RR_mem one_pos X).1) (iR measurable_id)).2 ?_
    refine lt_of_lt_of_le (by simp : (0:ℝ≥0∞) < ν univ) (measure_mono_ae ?_)
    have z : ∀ᵐ X ∂ν, X ≠ 0 := by simpa [ae_iff] using h.zero
    filter_upwards [z] with X hX _
    change RR 1 X ≠ 0
    have e0 : RR 1 0 = 0 := by simp [RR, lift_of, Rt]
    exact fun e => hX (RR_inj (e.trans e0.symm))
  obtain ⟨i0, W⟩ := cost_mean (c := c)
  have ip : Integrable (fun z : ℝ≥0∞ × ℝ≥0∞ => RR 1 z.1 * RR 1 z.2) (ν.prod ν) :=
      (iR measurable_id).mul_prod (iR measurable_id)
  have j1 : Integrable (fun z : ℝ≥0∞ × ℝ≥0∞ => RR 1 z.1 + RR 1 z.2 - 2*(RR 1 z.1 * RR 1 z.2)) (ν.prod ν) :=
    ((iR measurable_fst).add (iR measurable_snd)).sub (ip.const_mul 2)
  have j2 : Integrable (fun z : ℝ≥0∞ × ℝ≥0∞ => RR 1 z.1 - RR 1 z.1 * RR 1 z.2) (ν.prod ν) :=
      (iR measurable_fst).sub ip
  have v1 : ∫ z, RR 1 z.1 ∂ν.prod ν = m := by rw [integral_fun_fst]; simp [hm]
  have v2 : ∫ z, RR 1 z.2 ∂ν.prod ν = m := by rw [integral_fun_snd]; simp [hm]
  have v3 : ∫ z, RR 1 z.1 * RR 1 z.2 ∂ν.prod ν = m*m := integral_prod_mul _ _
  have p : ∀ᵐ z ∂expo.prod (ν.prod ν), 0 < z.1 := Measure.quasiMeasurePreserving_fst.ae expo_pos
  have E : m = next c ν (RR 1) := by rw [← next_eq (RR_cont one_pos), h.eq]
  have c0 s : 0 ≤ cost c s := (Real.exp_pos _).le
  have b1 : 1/(1 - min c 0/3) * (2*m - 2*(m*m)) ≤ ∫ z, RR 1 (grow c z.1 * (z.2.1 + z.2.2)) ∂expo.prod
      (ν.prod ν) := by
    rw [← W, show 2*m - 2*(m*m) = ∫ z, (RR 1 z.1 + RR 1 z.2 - 2*(RR 1 z.1 * RR 1 z.2)) ∂ν.prod ν by
      have e := integral_sub ((iR measurable_fst).add (iR measurable_snd)) (ip.const_mul 2)
      simp only [Pi.add_apply] at e
      rw [e, integral_add (iR measurable_fst) (iR measurable_snd), integral_const_mul, v1, v2,
          v3]; ring, ← integral_prod_mul]
    refine integral_mono_ae (i0.mul_prod j1)
        (iR (step_cont' c (g := fun z => z.1 + z.2) (by fun_prop)).measurable) (p.mono fun z hz => ?_)
    exact (mul_le_mul_of_nonneg_left RR_add (c0 _)).trans (RR_grow hz)
  have b2 : 1/(1 - min c 0/3) * (m - m*m) ≤ ∫ z, RR 1 (grow c z.1 * har z.2.1 z.2.2) ∂expo.prod
      (ν.prod ν) := by
    rw [← W, show m - m*m = ∫ z, (RR 1 z.1 - RR 1 z.1 * RR 1 z.2) ∂ν.prod ν by
      rw [integral_sub (iR measurable_fst) ip, v1, v3], ← integral_prod_mul]
    refine integral_mono_ae (i0.mul_prod j2) (iR (step_cont' c har_cont).measurable) (p.mono fun z hz => ?_)
    exact (mul_le_mul_of_nonneg_left RR_har (c0 _)).trans (RR_grow hz)
  rw [next] at E
  have d0 : 0 < 1 - min c 0/3 := by linarith [min_le_right c 0]
  rw [one_div_mul_eq_div, div_le_iff₀ d0] at b1 b2
  have K : m * (4/3*(1-m)) ≤ m * (1 - min c 0/3) := by nlinarith
  have K := le_of_mul_le_mul_left K pos
  rcases le_total c 0 with q | q
  · rw [min_eq_left q] at K; linarith [min_le_right 1 (1+c)]
  · rw [min_eq_right q] at K; linarith [min_le_left 1 (1+c)]

end SparseLaw.Slightly
