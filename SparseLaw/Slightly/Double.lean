module

public import SparseLaw.Slightly.Limit

@[expose] public section


/-! # The limit equation as a double integral

For X in [0,∞] let e_s(X) = exp(-s X), with e_s(∞) = 0. Then e_s(X + Y) = e_s(X) e_s(Y), and for an
exponential variable S and R_t(X) = X/(X+t)

  E e_{S/t}(X) = 1 - R_t(X),   E e_{S t}(X) = R_t(1/X).

So the right side of the limit equation is a double integral of R_t(X), R_t(X+Y) and R_t(1/(1/X+Y))
(`double_product` and `double_square` for its two terms). These are the two operations of the recursion on the cubic tree. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly

/-- X/(X+t) on [0,∞]. -/
def RR (t : ℝ) : ℝ≥0∞ → ℝ := lift (Rt t) 1
/-- t X/(X+t)² on [0,∞]. -/
def DD (t : ℝ) : ℝ≥0∞ → ℝ := lift (Dt t) 0
/-- exp(-s X) on [0,∞]. -/
def ee (s : ℝ) : ℝ≥0∞ → ℝ := lift (fun x => Real.exp (-(s*x))) 0
/-- The operation 1/(1/X + Y). -/
def har (X Y : ℝ≥0∞) : ℝ≥0∞ := (X⁻¹ + Y)⁻¹

variable {s t : ℝ} {X Y : ℝ≥0∞} {ρ : Measure ℝ≥0∞} [IsFiniteMeasure ρ]

lemma RR_cont (ht : 0 < t) : Continuous (RR t) := lift_cont (Rt_cont ht) Rt_top
lemma DD_cont (ht : 0 < t) : Continuous (DD t) := lift_cont (Dt_test ht).cont (Dt_test ht).top

lemma RR_mem (ht : 0 < t) (X : ℝ≥0∞) : RR t X ∈ Icc (0:ℝ) 1 := by
  by_cases h : X = ∞
  · simp [RR, h]
  · rw [RR, lift_of _ _ h, Rt]
    exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩

lemma DD_eq (ht : 0 < t) (X : ℝ≥0∞) : DD t X = RR t X * (1 - RR t X) := by
  by_cases h : X = ∞
  · simp [RR, DD, h]
  · rw [RR, DD, lift_of _ _ h, lift_of _ _ h, Dt_eq _ ENNReal.toReal_nonneg ht]

lemma ee_mem (hs : 0 ≤ s) (X : ℝ≥0∞) : ee s X ∈ Icc (0:ℝ) 1 := by
  by_cases h : X = ∞
  · simp [ee, h]
  · rw [ee, lift_of _ _ h]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))⟩

lemma ee_add : ee s (X + Y) = ee s X * ee s Y := by
  by_cases h : X = ∞
  · simp [ee, h]
  by_cases h' : Y = ∞
  · simp [ee, h']
  rw [ee, lift_of _ _ h, lift_of _ _ h', lift_of _ _ (ENNReal.add_ne_top.2 ⟨h, h'⟩), ← Real.exp_add,
    ENNReal.toReal_add h h']
  congr 1
  ring

lemma ee_meas {α : Type*} [MeasurableSpace α] {f : α → ℝ} {g : α → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) :
    Measurable fun a => ee (f a) (g a) := by
  have hg' := hg.ennreal_toReal
  exact Measurable.ite (hg (measurableSet_singleton ∞)) measurable_const (hf.mul hg').neg.exp

lemma lift_exp : lift (one_sub_exp s) 1 X = 1 - ee s X := by
  by_cases h : X = ∞
  · simp [ee, h]
  · rw [ee, lift_of _ _ h, lift_of _ _ h, one_sub_exp]

lemma lift_Pt : lift (Pt s) 1 X = ee s X⁻¹ := by
  by_cases h : X = ∞
  · simp [ee, h, lift_of]
  by_cases h0 : X = 0
  · simp [ee, h0, lift_of, Pt]
  · rw [ee, lift_of _ _ h, lift_of _ _ (ENNReal.inv_ne_top.2 h0), Pt,
      ite_eq_right (ENNReal.toReal_pos h0 h).ne',
      ENNReal.toReal_inv, div_eq_mul_inv]

/-- E exp(-(S/t) X) = 1 - X/(X+t). -/
lemma expo_ee (ht : 0 < t) (X : ℝ≥0∞) : ∫ s, ee (s/t) X ∂expo = 1 - RR t X := by
  by_cases h : X = ∞
  · simp [ee, RR, h]
  · have x0 : 0 ≤ X.toReal := ENNReal.toReal_nonneg
    rw [RR, lift_of _ _ h, Rt]
    simp only [ee, lift_of _ _ h]
    have := expo_exp (y := X.toReal/t) (by positivity)
    simp only [div_mul_eq_mul_div, ← mul_div_assoc] at this ⊢
    rw [this]
    field_simp
    ring

/-- E exp(-S t X) = R_t(1/X). -/
lemma expo_ee_inv (ht : 0 < t) (X : ℝ≥0∞) : ∫ s, ee (s*t) X ∂expo = RR t X⁻¹ := by
  by_cases h : X = ∞
  · simp [ee, RR, h, lift_of, Rt]
  by_cases h0 : X = 0
  · simp [ee, RR, h0, lift_of]
  · have x0 : 0 < X.toReal := ENNReal.toReal_pos h0 h
    rw [RR, lift_of _ _ (ENNReal.inv_ne_top.2 h0), Rt, ENNReal.toReal_inv]
    simp only [ee, lift_of _ _ h]
    have := expo_exp (y := t*X.toReal) (by positivity)
    simp only [← mul_assoc] at this
    rw [this]
    field_simp

lemma expo_ee_int {f : ℝ → ℝ} (hf : Measurable f) (h : ∀ᵐ s ∂expo, 0 ≤ f s) (X : ℝ≥0∞) :
    Integrable (fun s => ee (f s) X) expo := by
  refine .of_bound (ee_meas hf measurable_const).aestronglyMeasurable 1 (h.mono fun s hs => ?_)
  rw [Real.norm_of_nonneg (ee_mem hs X).1]
  exact (ee_mem hs X).2

lemma har_meas : Measurable fun z : ℝ≥0∞ × ℝ≥0∞ => har z.1 z.2 := (measurable_fst.inv.add measurable_snd).inv

/-- Fubini for products of exponential functions. -/
lemma expo_swap {ρ' : Measure ℝ≥0∞} [IsFiniteMeasure ρ'] {f : ℝ → ℝ≥0∞ → ℝ} {g : ℝ → ℝ≥0∞ → ℝ}
    (mf : Measurable fun z : ℝ × ℝ≥0∞ => f z.1 z.2)
    (mg : Measurable fun z : ℝ × ℝ≥0∞ => g z.1 z.2) (hf : ∀ s, 0 < s → ∀ X, |f s X| ≤ 1) (hg : ∀ s,
        0 < s → ∀ X, |g s X| ≤ 1) :
    ∫ s, (∫ X, f s X ∂ρ) * ∫ Y, g s Y ∂ρ' ∂expo = ∫ z, ∫ s, f s z.1 * g s z.2 ∂expo ∂ρ.prod ρ' := by
  simp_rw [← integral_prod_mul]
  rw [integral_integral_swap]
  have m : Measurable fun z : ℝ × (ℝ≥0∞ × ℝ≥0∞) => f z.1 z.2.1 * g z.1 z.2.2 :=
    (mf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (mg.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  refine .of_bound m.aestronglyMeasurable 1 ?_
  have : ∀ᵐ z ∂expo.prod (ρ.prod ρ'), 0 < z.1 := Measure.quasiMeasurePreserving_fst.ae expo_pos
  filter_upwards [this] with z hz
  simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (hf _ hz _) (hg _ hz _) (abs_nonneg _) zero_le_one).trans (mul_one _).le

lemma double_product (ht : 0 < t) : ∫ s, Be ρ (s*t) * Al ρ (s*t) ∂expo =
    ∫ z, (RR t z.1 - RR t (har z.1 z.2)) ∂ρ.prod ρ := by
  simp only [Be, Al, lift_exp, lift_Pt]
  have m1 : Measurable fun z : ℝ × ℝ≥0∞ => ee (z.1*t) z.2⁻¹ :=
    ee_meas (measurable_fst.mul_const t) measurable_snd.inv
  have m2 : Measurable fun z : ℝ × ℝ≥0∞ => 1 - ee (z.1*t) z.2 :=
    (ee_meas (measurable_fst.mul_const t) measurable_snd).const_sub 1
  rw [expo_swap (f := fun s X => ee (s*t) X⁻¹) (g := fun s Y => 1 - ee (s*t) Y) m1 m2
    (fun s hs X => by rw [abs_of_nonneg (ee_mem (by positivity) _).1]; exact (ee_mem (by positivity) _).2)
    (fun s hs X => by
      have := ee_mem (s := s*t) (by positivity) X
      rw [abs_of_nonneg (by linarith [this.2])]; linarith [this.1])]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have e : ∀ s, ee (s*t) z.1⁻¹ * (1 - ee (s*t) z.2) = ee (s*t) z.1⁻¹ - ee (s*t) (z.1⁻¹ + z.2) := fun s => by
    rw [ee_add]; ring
  have p : ∀ᵐ s ∂expo, 0 ≤ s*t := expo_pos.mono fun s hs => by have : 0 < s := hs; positivity
  simp only [e]
  rw [integral_sub (expo_ee_int (by fun_prop) p _) (expo_ee_int (by fun_prop) p _), expo_ee_inv ht,
      expo_ee_inv ht, inv_inv, har]

lemma double_square (ht : 0 < t) : ∫ s, Al ρ (s/t)^2/2 ∂expo =
    ∫ z, (RR t z.1 + RR t z.2 - RR t (z.1 + z.2))/2 ∂ρ.prod ρ := by
  simp only [Al, lift_exp, integral_div, sq]
  congr 1
  have m : Measurable fun z : ℝ × ℝ≥0∞ => 1 - ee (z.1/t) z.2 :=
    (ee_meas (measurable_fst.div_const t) measurable_snd).const_sub 1
  have b : ∀ s : ℝ, 0 < s → ∀ X, |1 - ee (s/t) X| ≤ 1 := fun s hs X => by
    have := ee_mem (s := s/t) (by positivity) X
    rw [abs_of_nonneg (by linarith [this.2])]; linarith [this.1]
  rw [expo_swap (f := fun s X => 1 - ee (s/t) X) (g := fun s Y => 1 - ee (s/t) Y) m m b b]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have e : ∀ s, (1 - ee (s/t) z.1) * (1 - ee (s/t) z.2) = 1 - ee
      (s/t) z.1 - (ee (s/t) z.2 - ee (s/t) (z.1 + z.2)) :=
    fun s => by rw [ee_add]; ring
  have p : ∀ᵐ s ∂expo, 0 ≤ s/t := expo_pos.mono fun s hs => by have : 0 < s := hs; positivity
  have i X : Integrable (fun s => ee (s/t) X) expo := expo_ee_int (by fun_prop) p X
  have i1 : Integrable (fun s => 1 - ee (s/t) z.1) expo := (integrable_const _).sub (i _)
  have i2 : Integrable (fun s => ee (s/t) z.2 - ee (s/t) (z.1+z.2)) expo := (i _).sub (i _)
  simp only [e]
  rw [integral_sub i1 i2, integral_sub (integrable_const _) (i _), integral_sub (i _) (i _), expo_ee ht,
      expo_ee ht, expo_ee ht]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  ring

end SparseLaw.Slightly
