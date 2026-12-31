module

public import SparseLaw.Slightly.Double
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The mass and the atom at infinity

Let ρ be a finite measure on (0,∞] that solves the limit equation, with mass M and an atom of mass N at
infinity. The limits t → 0 and t → ∞ of the equation are

  M = M²/2 + M N,   N = M N + N²/2.

So (M,N) is (0,0), (2,0) or (2/3,2/3) (`atoms`). In the second case the limit is a law on (0,∞), up to the
factor 2. In the third case all of ρ sits at infinity. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly

/-- The limit equation, as a double integral. -/
def Solves (c : ℝ) (ρ : Measure ℝ≥0∞) : Prop := ∀ t > 0, ∫ X, RR t X ∂ρ + c * ∫ X, DD t X ∂ρ =
  2 * ρ.real univ * ∫ X, RR t X ∂ρ - ∫ z, RR t (har z.1 z.2) ∂ρ.prod ρ - (∫ z, RR t (z.1 + z.2) ∂ρ.prod ρ)/2

section
variable {α : Type*} [MeasurableSpace α] {m : Measure α} [IsFiniteMeasure m] {g : α → ℝ≥0∞} {t : ℝ}

lemma RR_int (hg : Measurable g) (ht : 0 < t) : Integrable (fun a => RR t (g a)) m := by
  refine .of_bound ((RR_cont ht).measurable.comp hg).aestronglyMeasurable 1 (.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (RR_mem ht _).1]
  exact (RR_mem ht _).2

/-- The limits t → 0 and t → ∞ of X/(X+t). -/
private lemma RR_zero {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (X : ℝ≥0∞) :
    Tendsto (fun n => RR (u n) X) atTop (𝓝 (({0}ᶜ : Set ℝ≥0∞).indicator 1 X)) := by
  by_cases h : X = ∞
  · simp [RR, h]
  by_cases h1 : X = 0
  · simp [RR, h1, lift_of, Rt]
  · have p := ENNReal.toReal_pos h1 h
    have : Tendsto (fun n => X.toReal/(X.toReal + u n)) atTop (𝓝 (X.toReal/(X.toReal + 0))) :=
      tendsto_const_nhds.div (hu.const_add _) (by simpa using p.ne')
    rw [add_zero, div_self p.ne'] at this
    simpa [RR, lift_of _ _ h, Rt, h1] using this

private lemma RR_top {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) (X : ℝ≥0∞) :
    Tendsto (fun n => RR (u n) X) atTop (𝓝 (({∞} : Set ℝ≥0∞).indicator 1 X)) := by
  by_cases h : X = ∞
  · simp [RR, h]
  · have : Tendsto (fun n => X.toReal/(X.toReal + u n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ hu)
    simpa [RR, lift_of _ _ h, Rt, h] using this

private lemma dom {u : ℕ → ℝ} (h0 : ∀ n, 0 < u n) (hg : Measurable g) {S : Set ℝ≥0∞} (mS : MeasurableSet S)
    (h : ∀ X, Tendsto (fun n => RR (u n) X) atTop (𝓝 (S.indicator 1 X))) :
    Tendsto (fun n => ∫ a, RR (u n) (g a) ∂m) atTop (𝓝 (m.real (g ⁻¹' S))) ∧
      Tendsto (fun n => ∫ a, DD (u n) (g a) ∂m) atTop (𝓝 0) := by
  constructor
  · rw [← integral_indicator_one (hg mS)]
    exact tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => ((RR_cont (h0 n)).measurable.comp hg).aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall fun a => by
        rw [Real.norm_of_nonneg (RR_mem (h0 n) _).1]; exact (RR_mem (h0 n) _).2) (.of_forall fun a => h (g a))
  · rw [show (0:ℝ) = ∫ _, (0:ℝ) ∂m by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => ((DD_cont (h0 n)).measurable.comp hg).aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall fun a => ?_) (.of_forall fun a => ?_)
    · obtain ⟨x, y⟩ := RR_mem (h0 n) (g a)
      rw [DD_eq (h0 n), Real.norm_of_nonneg (mul_nonneg x (by linarith))]
      nlinarith
    · simp only [DD_eq (h0 _)]
      have := (h (g a)).mul ((h (g a)).const_sub 1)
      convert this using 2
      by_cases q : g a ∈ S <;> simp [q]

end

variable {c : ℝ} {ρ : Measure ℝ≥0∞} [IsFiniteMeasure ρ]

/-- The limit equation in terms of the operations of the recursion. -/
lemma solves_of (h : ∀ t > 0, ∫ X, RR t X ∂ρ + c * ∫ X, DD t X ∂ρ =
    ∫ s, Be ρ (s*t) * Al ρ (s*t) ∂expo + ∫ s, Al ρ (s/t)^2/2 ∂expo) : Solves c ρ := by
  intro t ht
  have i1 : Integrable (fun z : ℝ≥0∞ × ℝ≥0∞ => RR t z.1 + RR t z.2) (ρ.prod ρ) :=
    (RR_int measurable_fst ht).add (RR_int measurable_snd ht)
  have i2 : Integrable (fun z : ℝ≥0∞ × ℝ≥0∞ => RR t (z.1 + z.2)) (ρ.prod ρ) :=
      RR_int (measurable_fst.add measurable_snd) ht
  rw [h t ht, double_product ht, double_square ht,
      integral_sub (RR_int measurable_fst ht) (RR_int har_meas ht), integral_div,
    integral_sub i1 i2,
    integral_add (RR_int measurable_fst ht) (RR_int measurable_snd ht), integral_fun_fst, integral_fun_snd]
  simp only [smul_eq_mul]
  ring

private lemma harTop {X Y : ℝ≥0∞} : har X Y = ∞ ↔ X = ∞ ∧ Y = 0 := by simp [har]
private lemma harZero {X Y : ℝ≥0∞} : har X Y = 0 ↔ X = 0 ∨ Y = ∞ := by simp [har]

/-- The two equations for the mass and the atom at infinity. -/
theorem mass_eq (h : Solves c ρ) (h0 : ρ {0} = 0) :
    ρ.real univ = ρ.real univ^2/2 + ρ.real univ * ρ.real {∞} ∧ ρ.real {∞} = ρ.real univ * ρ.real {∞} +
        ρ.real {∞}^2/2 := by
  set M := ρ.real univ
  set N := ρ.real {∞}
  have z : ρ.real {0} = 0 := by simp [Measure.real, h0]
  have F : ρ.real {∞}ᶜ = M - N := measureReal_compl (measurableSet_singleton _)
  have Z : ρ.real {0}ᶜ = M := by rw [measureReal_compl (measurableSet_singleton _), z, sub_zero]
  have hs : Measurable fun z : ℝ≥0∞ × ℝ≥0∞ => z.1 + z.2 := measurable_fst.add measurable_snd
  constructor
  · have p (n : ℕ) : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
    have L := fun X => RR_zero tendsto_one_div_add_atTop_nhds_zero_nat X
    have mS : MeasurableSet ({0}ᶜ : Set ℝ≥0∞) := (measurableSet_singleton _).compl
    obtain ⟨a1, a2⟩ := dom (m := ρ) p measurable_id mS L
    obtain ⟨b1, -⟩ := dom (m := ρ.prod ρ) p har_meas mS L
    obtain ⟨d1, -⟩ := dom (m := ρ.prod ρ) p hs mS L
    have e1 : (fun z : ℝ≥0∞ × ℝ≥0∞ => har z.1 z.2) ⁻¹' {0}ᶜ = {0}ᶜ ×ˢ {∞}ᶜ := by ext z; simp [harZero]
    have e2 : (fun z : ℝ≥0∞ × ℝ≥0∞ => z.1 + z.2) ⁻¹' {0}ᶜ = ({0} ×ˢ {0})ᶜ := by
        ext z; simp [-singleton_prod_singleton]
    rw [preimage_id, Z] at a1
    rw [e1, measureReal_prod_prod, Z, F] at b1
    rw [e2, measureReal_compl ((measurableSet_singleton _).prod (measurableSet_singleton _)),
        measureReal_prod_prod, z, mul_zero, sub_zero,
      ← univ_prod_univ, measureReal_prod_prod] at d1
    have T := (((a1.const_mul (2*M)).sub b1).sub (d1.div_const 2))
    have := tendsto_nhds_unique (a1.add (a2.const_mul c)) (T.congr fun n => (h _ (p n)).symm)
    change M + c*0 = 2*M*M - M*(M-N) - M*M/2 at this
    linarith
  · have p (n : ℕ) : (0:ℝ) < (n:ℝ)+1 := by positivity
    have L := fun X => RR_top (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop) X
    have mS : MeasurableSet ({∞} : Set ℝ≥0∞) := measurableSet_singleton _
    obtain ⟨a1, a2⟩ := dom (m := ρ) p measurable_id mS L
    obtain ⟨b1, -⟩ := dom (m := ρ.prod ρ) p har_meas mS L
    obtain ⟨d1, -⟩ := dom (m := ρ.prod ρ) p hs mS L
    have e1 : (fun z : ℝ≥0∞ × ℝ≥0∞ => har z.1 z.2) ⁻¹' {∞} = {∞} ×ˢ {0} := by
        ext z; simp [harTop, -singleton_prod_singleton]
    have e2 : (fun z : ℝ≥0∞ × ℝ≥0∞ => z.1 + z.2) ⁻¹' {∞} = ({∞}ᶜ ×ˢ {∞}ᶜ)ᶜ := by ext z; simp; tauto
    rw [preimage_id] at a1
    rw [e1, measureReal_prod_prod, z, mul_zero] at b1
    rw [e2, measureReal_compl (mS.compl.prod mS.compl), measureReal_prod_prod, F, ← univ_prod_univ,
        measureReal_prod_prod] at d1
    have T := (((a1.const_mul (2*M)).sub b1).sub (d1.div_const 2))
    have := tendsto_nhds_unique (a1.add (a2.const_mul c)) (T.congr fun n => (h _ (p n)).symm)
    change N + c*0 = 2*M*N - 0 - (M*M - (M-N)*(M-N))/2 at this
    linarith

/-- **The three cases.** -/
theorem atoms (h : Solves c ρ) (h0 : ρ {0} = 0) (pos : 0 < ρ.real univ) :
    (ρ.real univ = 2 ∧ ρ {∞} = 0) ∨ (ρ.real {∞} = 2/3 ∧ ρ {∞}ᶜ = 0) := by
  obtain ⟨e1, e2⟩ := mass_eq h h0
  have F : ρ.real {∞}ᶜ = ρ.real univ - ρ.real {∞} := measureReal_compl (measurableSet_singleton _)
  set M := ρ.real univ
  set N := ρ.real {∞} with hN
  have e1 : 1 = M/2 + N := mul_left_cancel₀ pos.ne' (by linarith)
  by_cases n : N = 0
  · left
    exact ⟨by linarith, by simpa [hN, Measure.real, ENNReal.toReal_eq_zero_iff] using n⟩
  · right
    have e2 : 1 = M + N/2 := mul_left_cancel₀ n (by linarith)
    refine ⟨by linarith, ?_⟩
    have : ρ.real {∞}ᶜ = 0 := by rw [F]; linarith
    simpa [Measure.real, ENNReal.toReal_eq_zero_iff] using this

end SparseLaw.Slightly
