module

public import SparseLaw.Slightly.Moments
public import SparseLaw.Slightly.Pairs

@[expose] public section


/-! # Averages over vertices and edges

Let π be a fixed law of pairs, and let κ be the law before the growth. Take a vertex with three independent
inputs a, y, b with law π. Its outputs are u₁(a,b), u₀(y,b) and u₀(y,a). At a uniformly chosen leg the input
I has law π, the output O has law κ, and they are independent. This gives the average over a vertex
(`vertex_mean`). An edge has two independent ends O', O with law κ, and I is O' after the growth. So a
function of (I,O) that changes its sign when O' and O are exchanged has mean zero (`edge_swap`).

The logarithms of the values are integrable under π and κ (`Tame`). -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly

variable {c c' : ℝ} {u v : Bool → Two → ℝ≥0∞} {ν : Measure ℝ≥0∞} {π : Measure Two}

lemma mix2_prob [IsProbabilityMeasure π] (mu : ∀ b, Measurable (u b)) (mv : ∀ b, Measurable (v b)) :
    IsProbabilityMeasure (mix2 u v π) := by
  constructor
  rw [mix2, add_apply, smul_apply, smul_apply, Measure.map_apply (both_meas mu mv _) .univ,
    Measure.map_apply (both_meas mu mv _) .univ, preimage_univ, preimage_univ, measure_univ, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, third_add]

/-- Integrals under a change of variables that preserves the law. -/
lemma integral_comp_of {α : Type} [MeasurableSpace α] {μ : Measure α} {T : α → α}
    (h : MeasurePreserving T μ μ) {g : α → ℝ}
    (mg : Measurable g) : ∫ z, g (T z) ∂μ = ∫ z, g z ∂μ := by
  conv_rhs => rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable mg.aestronglyMeasurable).symm

/-! ### The vertex -/

section vertex
variable [IsProbabilityMeasure π]

/-- Move the middle point to the front. -/
private lemma turn : MeasurePreserving (fun z : Two × (Two × Two) => (z.2.1, (z.1, z.2.2)))
    (π.prod (π.prod π)) (π.prod (π.prod π)) :=
  (measurePreserving_prodAssoc π π π).comp
      (((Measure.measurePreserving_swap (μ := π) (ν := π)).prod (MeasurePreserving.id π)).comp
    ((measurePreserving_prodAssoc π π π).symm _))

/-- Exchange the last two points. -/
private lemma flip : MeasurePreserving (fun z : Two × (Two × Two) => (z.1, (z.2.2, z.2.1)))
    (π.prod (π.prod π)) (π.prod (π.prod π)) :=
  (MeasurePreserving.id π).prod Measure.measurePreserving_swap

/-- The average over the three legs of a vertex. -/
theorem vertex_mean (mu : ∀ b, Measurable (u b)) (mv : ∀ b, Measurable (v b)) {f : Two × Two → ℝ}
    (mf : Measurable f)
    (i : Integrable f (π.prod (mix2 u v π))) :
    Integrable (fun z : Two × (Two × Two) => f (z.1, both u v false z.2) + f (z.2.2, both u v false (z.2.1,
        z.1)) +
      f (z.2.1, both u v true (z.1, z.2.2))) (π.prod (π.prod π)) ∧
    ∫ z, (f (z.1, both u v false z.2) + f (z.2.2, both u v false (z.2.1, z.1)) + f (z.2.1,
        both u v true (z.1, z.2.2)))
      ∂π.prod (π.prod π) = 3 * ∫ z, f z ∂π.prod (mix2 u v π) := by
  have m (b : Bool) : Measurable fun z : Two × (Two × Two) => (z.1, both u v b z.2) :=
    measurable_fst.prodMk ((both_meas mu mv b).comp measurable_snd)
  have e (b : Bool) : π.prod ((π.prod π).map (both u v b)) = (π.prod (π.prod π)).map fun z => (z.1,
      both u v b z.2) := by
    have := Measure.map_prod_map π (π.prod π) measurable_id (both_meas mu mv b)
    rw [Measure.map_id] at this
    exact this
  have sp (b : Bool) : SFinite ((π.prod π).map (both u v b)) := inferInstance
  rw [mix2, Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right, e, e] at i ⊢
  obtain ⟨i1, i2⟩ := integrable_add_measure.1 i
  have j1 := (integrable_smul_measure (by simp) ENNReal.ofReal_ne_top).1 i1
  have j2 := (integrable_smul_measure (by simp) ENNReal.ofReal_ne_top).1 i2
  rw [integral_add_measure i1 i2, integral_smul_measure, integral_smul_measure,
      integral_map (m _).aemeasurable mf.aestronglyMeasurable,
    integral_map (m _).aemeasurable mf.aestronglyMeasurable, ENNReal.toReal_ofReal
        (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  have k1 : Integrable (fun z : Two × (Two × Two) => f (z.1, both u v true z.2)) (π.prod (π.prod π)) :=
    (integrable_map_measure mf.aestronglyMeasurable (m _).aemeasurable).1 j1
  have k2 : Integrable (fun z : Two × (Two × Two) => f (z.1, both u v false z.2)) (π.prod (π.prod π)) :=
    (integrable_map_measure mf.aestronglyMeasurable (m _).aemeasurable).1 j2
  have t1 : MeasurePreserving _ (π.prod (π.prod π)) (π.prod (π.prod π)) := turn
  have t2 := (turn (π := π)).comp (flip (π := π))
  have l1 : Integrable (fun z : Two × (Two × Two) => f (z.2.1, both u v true (z.1, z.2.2)))
      (π.prod (π.prod π)) :=
    t1.integrable_comp_of_integrable k1
  have l2 : Integrable (fun z : Two × (Two × Two) => f (z.2.2, both u v false (z.1, z.2.1)))
      (π.prod (π.prod π)) :=
    t2.integrable_comp_of_integrable k2
  have l3 : Integrable (fun z : Two × (Two × Two) => f (z.2.2, both u v false (z.2.1, z.1)))
      (π.prod (π.prod π)) :=
    t1.integrable_comp_of_integrable l2
  have mm (b : Bool) := mf.comp (m b)
  have v1 : ∫ z, f (z.2.1, both u v true (z.1, z.2.2)) ∂π.prod (π.prod π) = ∫ z, f (z.1,
      both u v true z.2) ∂π.prod (π.prod π) :=
    integral_comp_of t1 (mm true)
  have v3 : ∫ z, f (z.2.2, both u v false (z.2.1, z.1)) ∂π.prod (π.prod π) = ∫ z, f (z.1,
      both u v false z.2) ∂π.prod (π.prod π) :=
    integral_comp_of (t2.comp t1) (mm false)
  have k4 : Integrable (fun z : Two × (Two × Two) => f (z.1, both u v false z.2) + f (z.2.2,
      both u v false (z.2.1, z.1)))
      (π.prod (π.prod π)) := k2.add l3
  refine ⟨k4.add l1, ?_⟩
  rw [integral_add k4 l1, integral_add k2 l3, v1, v3]
  simp only [smul_eq_mul]
  ring

end vertex

/-! ### The edge -/

/-- The input at an edge comes from the other end. -/
lemma Pair.edge (h : Pair c c' u v π) (mu : ∀ b, Measurable (u b)) (mv : ∀ b, Measurable (v b)) :
    MeasurePreserving (fun z : ℝ × (Two × Two) => (lift2 c c' (z.1, z.2.1), z.2.2))
        (expo.prod ((mix2 u v π).prod (mix2 u v π)))
      (π.prod (mix2 u v π)) := by
  have := h.prob
  have := mix2_prob (π := π) mu mv
  have a : MeasurePreserving (lift2 c c') (expo.prod (mix2 u v π)) π := ⟨lift2_meas, h.eq⟩
  have b := a.prod (MeasurePreserving.id (mix2 u v π))
  have a' := (measurePreserving_prodAssoc expo (mix2 u v π) (mix2 u v π)).symm _
  have e : (fun z : ℝ × (Two × Two) => (lift2 c c' (z.1, z.2.1), z.2.2)) =
      Prod.map (lift2 c c') id ∘ (MeasurableEquiv.prodAssoc (α := ℝ) (β := Two) (γ := Two)).symm := rfl
  rw [e]
  exact b.comp a'

/-- Exchange the two ends of an edge. -/
lemma edge_swap {κ : Measure Two} [IsProbabilityMeasure κ] {f : ℝ × (Two × Two) → ℝ} (mf : Measurable f) :
    ∫ z, f (z.1, (z.2.2, z.2.1)) ∂expo.prod (κ.prod κ) = ∫ z, f z ∂expo.prod (κ.prod κ) :=
  integral_comp_of ((MeasurePreserving.id expo).prod Measure.measurePreserving_swap) mf

/-! ### Logarithms -/

/-- The logarithm. -/
def lg (X : ℝ≥0∞) : ℝ := Real.log X.toReal

lemma lg_meas : Measurable lg := Real.measurable_log.comp ENNReal.measurable_toReal

lemma lg_grow {s : ℝ} {X : ℝ≥0∞} (h0 : X ≠ 0) (h1 : X ≠ ∞) : lg (grow c s * X) = c/3*s + lg X := by
  rw [lg, ENNReal.toReal_mul, grow, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Real.log_mul (Real.exp_pos _).ne'
    (ENNReal.toReal_pos h0 h1).ne', Real.log_exp, lg]

/-- Moments of small order bound the logarithm. -/
lemma lg_int [IsProbabilityMeasure ν] {γ : ℝ} (h0 : 0 < γ) (m : ∫⁻ X, X^γ ∂ν ≠ ∞) (m' : ∫⁻ X,
    (X⁻¹)^γ ∂ν ≠ ∞) : Integrable lg ν := by
  refine ⟨lg_meas.aestronglyMeasurable, ?_⟩
  have b X : ‖lg X‖ₑ ≤ ENNReal.ofReal (1/γ) * (X^γ + (X⁻¹)^γ) := by
    by_cases z : X = 0
    · simp [z, lg]
    by_cases t : X = ∞
    · simp [t, lg]
    have p := ENNReal.toReal_pos z t
    set x := X.toReal
    have e : X = ENNReal.ofReal x := (ENNReal.ofReal_toReal t).symm
    rw [e, ← ENNReal.ofReal_inv_of_pos p, ENNReal.ofReal_rpow_of_pos p,
        ENNReal.ofReal_rpow_of_pos (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul
          (by positivity), ← ofReal_norm, lg,
      ENNReal.toReal_ofReal p.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_div_mul_eq_div, le_div_iff₀ h0, Real.norm_eq_abs, Real.inv_rpow p.le, Real.rpow_def_of_pos p,
        ← Real.exp_neg]
    have a := Real.add_one_le_exp (Real.log x*γ)
    have a' := Real.add_one_le_exp (-(Real.log x*γ))
    have q := Real.exp_pos (Real.log x*γ)
    have q' := Real.exp_pos (-(Real.log x*γ))
    rcases abs_cases (Real.log x) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  refine (lintegral_mono b).trans_lt ?_
  rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨m.lt_top, m'.lt_top⟩)

lemma Fixed.lg_int (h : Fixed c ν) : Integrable lg ν := by
  have := h.prob
  have p : 0 < 1/(2*(|c|+1)) := by positivity
  obtain ⟨m, m'⟩ := h.moment p (by rw [div_le_one (by positivity)]; linarith [abs_nonneg c]) (by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]; linarith [abs_nonneg c])
  exact Slightly.lg_int p m m'

/-- A law on (0,∞) with integrable logarithm. -/
structure Tame (ν : Measure ℝ≥0∞) : Prop where
  ne : ∀ᵐ X ∂ν, X ≠ 0 ∧ X ≠ ∞
  int : Integrable lg ν

lemma Fixed.tame (h : Fixed c ν) : Tame ν := by
  have a : ∀ᵐ X ∂ν, X ≠ 0 := by simpa [ae_iff] using h.zero
  have b : ∀ᵐ X ∂ν, X ≠ ∞ := by simpa [ae_iff] using h.top
  exact ⟨a.and b, h.lg_int⟩

/-- The growth can be removed. -/
lemma Tame.before {κ : Measure ℝ≥0∞} [IsProbabilityMeasure κ] (h : Tame ν)
    (e : (expo.prod κ).map (fun z => grow c z.1 * z.2) = ν) : Tame κ := by
  have a : ∀ᵐ s ∂expo, ∀ᵐ X ∂κ, grow c s * X ≠ 0 ∧ grow c s * X ≠ ∞ :=
    Measure.ae_ae_of_ae_prod (ae_of_ae_map step_meas.aemeasurable (e ▸ h.ne))
  have i : Integrable (fun z : ℝ × ℝ≥0∞ => lg (grow c z.1 * z.2)) (expo.prod κ) :=
    (integrable_map_measure lg_meas.aestronglyMeasurable step_meas.aemeasurable).1 (e ▸ h.int)
  obtain ⟨s, a, i⟩ := (a.and i.prod_right_ae).exists
  have n : ∀ᵐ X ∂κ, X ≠ 0 ∧ X ≠ ∞ :=
      a.mono fun X hX => ⟨fun h => hX.1 (by rw [h, mul_zero]), fun h => hX.2 (by
    rw [h, ENNReal.mul_top grow_ne_zero])⟩
  refine ⟨n, (i.sub (integrable_const (c/3*s))).congr (n.mono fun X hX => ?_)⟩
  simp only [Pi.sub_apply]
  rw [lg_grow hX.1 hX.2]; ring

end SparseLaw.Slightly
