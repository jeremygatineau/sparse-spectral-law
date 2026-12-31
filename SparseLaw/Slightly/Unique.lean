module

public import SparseLaw.Slightly.Balance
public import SparseLaw.Slightly.Vertex

@[expose] public section


/-! # The fixed law is unique

For each c there is at most one fixed law (`Fixed.unique`). Take a fixed coupling of two fixed laws. For a
leg with input I = (i, i') and output O = (o, o') let

  Φ(I,O) = Δp (Δ log i - Δ log o),   p = io/(1 + io),

where Δ is the difference of the two components. By the inequality at a vertex the sum of Φ over the three
legs is nonnegative. Its mean is zero, since Φ changes its sign when the two ends of an edge are exchanged.
So the sum is zero, and the products of the inputs at two legs agree in both components. The logarithm of
i/i' then has the same value -k as its independent copy has the value k, so it is zero. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly

variable {c c' : ℝ} {u v : Bool → Two → ℝ≥0∞} {ν ν' : Measure ℝ≥0∞} {π : Measure Two}

/-- The operations of `Fixed`. -/
def cubic (b : Bool) (z : Two) : ℝ≥0∞ := if b then z.1 + z.2 else har z.1 z.2

lemma cubic_cont (b : Bool) : Continuous (cubic b) := by
  cases b
  · exact har_cont
  · exact (by fun_prop : Continuous fun z : Two => z.1 + z.2)

lemma mix1_cubic : mix1 cubic ν = mix ν := rfl

/-- The flow through a leg. -/
def fl (X Y : ℝ≥0∞) : ℝ := flow X.toReal Y.toReal

lemma fl_mem (X Y : ℝ≥0∞) : 0 ≤ fl X Y ∧ fl X Y ≤ 1 := by
  have a : 0 ≤ X.toReal := ENNReal.toReal_nonneg
  have b : 0 ≤ Y.toReal := ENNReal.toReal_nonneg
  unfold fl flow
  exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩

lemma fl_meas : Measurable fun z : Two => fl z.1 z.2 := by unfold fl flow; fun_prop

/-- The flow through an edge is symmetric in its ends. -/
lemma fl_grow {s : ℝ} {X Y : ℝ≥0∞} : fl (grow c s * X) Y = fl (grow c s * Y) X := by
  simp only [fl, flow, ENNReal.toReal_mul]
  rw [mul_right_comm]

/-- Both components are tame before the growth. -/
lemma Pair.tame (h : Pair c c' u v π) (mu : ∀ b, Measurable (u b)) (mv : ∀ b, Measurable (v b))
    (t : Tame (π.map Prod.fst))
    (t' : Tame (π.map Prod.snd)) : Tame ((mix2 u v π).map Prod.fst) ∧ Tame ((mix2 u v π).map Prod.snd) := by
  have := h.prob
  have := mix2_prob (π := π) mu mv
  have m1 : Measurable (Prod.map id Prod.fst : ℝ × Two → ℝ × ℝ≥0∞) := by fun_prop
  have m2 : Measurable (Prod.map id Prod.snd : ℝ × Two → ℝ × ℝ≥0∞) := by fun_prop
  have p1 : IsProbabilityMeasure ((mix2 u v π).map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have p2 : IsProbabilityMeasure ((mix2 u v π).map Prod.snd) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have a := Measure.map_prod_map expo (mix2 u v π) measurable_id measurable_fst
  have b := Measure.map_prod_map expo (mix2 u v π) measurable_id measurable_snd
  rw [Measure.map_id] at a b
  constructor
  · refine t.before (c := c) ?_
    conv_rhs => rw [← h.eq]
    rw [a, Measure.map_map step_meas m1, Measure.map_map measurable_fst lift2_meas]
    rfl
  · refine t'.before (c := c') ?_
    conv_rhs => rw [← h.eq]
    rw [b, Measure.map_map step_meas m2, Measure.map_map measurable_snd lift2_meas]
    rfl

/-- The logarithms of both components are integrable, and both components are positive and finite. -/
lemma tame_pair {κ : Measure Two} (t : Tame (κ.map Prod.fst)) (t' : Tame (κ.map Prod.snd)) :
    (∀ᵐ z ∂κ, (z.1 ≠ 0 ∧ z.1 ≠ ∞) ∧ (z.2 ≠ 0 ∧ z.2 ≠ ∞)) ∧ Integrable (fun z => lg z.1) κ ∧ Integrable
        (fun z => lg z.2) κ :=
  ⟨(ae_of_ae_map (by fun_prop) t.ne).and (ae_of_ae_map (by fun_prop) t'.ne),
    (integrable_map_measure lg_meas.aestronglyMeasurable (by fun_prop)).1 t.int,
    (integrable_map_measure lg_meas.aestronglyMeasurable (by fun_prop)).1 t'.int⟩

/-- Δp (Δ log i - Δ log o). -/
def leg (z : Two × Two) : ℝ :=
    (fl z.1.1 z.2.1 - fl z.1.2 z.2.2) * ((lg z.1.1 - lg z.1.2) - (lg z.2.1 - lg z.2.2))

lemma leg_meas : Measurable leg := by
  have a := fl_meas.comp (by fun_prop : Measurable fun z : Two × Two => (z.1.1, z.2.1))
  have b := fl_meas.comp (by fun_prop : Measurable fun z : Two × Two => (z.1.2, z.2.2))
  exact (a.sub b).mul (((lg_meas.comp measurable_fst.fst).sub (lg_meas.comp measurable_fst.snd)).sub
    ((lg_meas.comp measurable_snd.fst).sub (lg_meas.comp measurable_snd.snd)))

/-- The mean over an edge vanishes. -/
private lemma leg_zero (h : Pair c c u v π) (mu : ∀ b, Measurable (u b)) (mv : ∀ b, Measurable (v b))
    (t : Tame (π.map Prod.fst))
    (t' : Tame (π.map Prod.snd)) : Integrable leg (π.prod (mix2 u v π)) ∧ ∫ z, leg z ∂π.prod (mix2 u v π) =
        0 := by
  have := h.prob
  have := mix2_prob (π := π) mu mv
  obtain ⟨-, i1, i2⟩ := tame_pair t t'
  obtain ⟨k, k'⟩ := h.tame mu mv t t'
  obtain ⟨n, j1, j2⟩ := tame_pair k k'
  constructor
  · refine Integrable.mono' (((i1.comp_fst (mix2 u v π)).abs.add (i2.comp_fst (mix2 u v π)).abs).add
      ((j1.comp_snd π).abs.add (j2.comp_snd π).abs)) leg_meas.aestronglyMeasurable (.of_forall fun z => ?_)
    obtain ⟨a, b⟩ := fl_mem z.1.1 z.2.1
    obtain ⟨a', b'⟩ := fl_mem z.1.2 z.2.2
    rw [leg, Real.norm_eq_abs, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩)).trans ?_
    exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))
  · have E := h.edge mu mv
    have mE := leg_meas.comp E.measurable
    rw [← E.map_eq, integral_map E.measurable.aemeasurable leg_meas.aestronglyMeasurable]
    have s := edge_swap (κ := mix2 u v π) mE
    have o : (fun z : ℝ × (Two × Two) => (leg ∘ fun z : ℝ × (Two × Two) => (lift2 c c (z.1, z.2.1),
        z.2.2)) (z.1, (z.2.2, z.2.1))) =ᵐ[
        expo.prod ((mix2 u v π).prod (mix2 u v π))] fun z => -(leg ∘ fun z : ℝ ×
            (Two × Two) => (lift2 c c (z.1, z.2.1), z.2.2)) z := by
      have a : ∀ᵐ z ∂expo.prod ((mix2 u v π).prod (mix2 u v π)),
          ((z.2.1.1 ≠ 0 ∧ z.2.1.1 ≠ ∞) ∧ (z.2.1.2 ≠ 0 ∧ z.2.1.2 ≠ ∞)) ∧
          ((z.2.2.1 ≠ 0 ∧ z.2.2.1 ≠ ∞) ∧ (z.2.2.2 ≠ 0 ∧ z.2.2.2 ≠ ∞)) := by
        have q := (Measure.quasiMeasurePreserving_fst (μ := mix2 u v π) (ν := mix2 u v π)).ae n
        have q' := (Measure.quasiMeasurePreserving_snd (μ := mix2 u v π) (ν := mix2 u v π)).ae n
        exact (Measure.quasiMeasurePreserving_snd (μ := expo) (ν := (mix2 u v π).prod (mix2 u v π))).ae
            (q.and q')
      filter_upwards [a] with z ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
      simp only [Function.comp_apply, leg, lift2]
      rw [lg_grow a1.1 a1.2, lg_grow a2.1 a2.2, lg_grow b1.1 b1.2, lg_grow b2.1 b2.2, fl_grow (X := z.2.2.1),
          fl_grow (X := z.2.2.2)]
      ring
    rw [integral_congr_ae o, integral_neg] at s
    have s : -∫ z, leg ((fun z : ℝ × (Two × Two) => (lift2 c c (z.1, z.2.1), z.2.2)) z) ∂expo.prod
        ((mix2 u v π).prod (mix2 u v π)) =
      ∫ z, leg ((fun z : ℝ × (Two × Two) => (lift2 c c (z.1, z.2.1), z.2.2)) z) ∂expo.prod
          ((mix2 u v π).prod (mix2 u v π)) := s
    linarith

/-- The real value of the second operation. -/
lemma har_real {X Y : ℝ≥0∞} (h0 : X ≠ 0) (h1 : X ≠ ∞) (h2 : Y ≠ ∞) : (har X Y).toReal =
    X.toReal/(1 + X.toReal*Y.toReal) := by
  have x0 := ENNReal.toReal_pos h0 h1
  have y0 : 0 ≤ Y.toReal := ENNReal.toReal_nonneg
  rw [har, ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.inv_ne_top.2 h0) h2, ENNReal.toReal_inv]
  field_simp

/-- **The fixed law is unique.** -/
theorem Fixed.unique (h : Fixed c ν) (h' : Fixed c ν') : ν = ν' := by
  have := h.prob
  have := h'.prob
  obtain ⟨π, P, e, e'⟩ :=
      exists_pair (c := c) (c' := c) cubic_cont cubic_cont (by rw [mix1_cubic]; exact h.eq)
    (by rw [mix1_cubic]; exact h'.eq)
  have := P.prob
  have m b := (cubic_cont b).measurable
  have t : Tame (π.map Prod.fst) := e ▸ h.tame
  have t' : Tame (π.map Prod.snd) := e' ▸ h'.tame
  obtain ⟨n, -, -⟩ := tame_pair t t'
  obtain ⟨i, z⟩ := leg_zero P m m t t'
  obtain ⟨I, Z⟩ := vertex_mean m m leg_meas i
  rw [z, mul_zero] at Z
  have key : ∀ᵐ z ∂π.prod (π.prod π), 0 ≤ leg (z.1, both cubic cubic false z.2) + leg (z.2.2,
      both cubic cubic false (z.2.1, z.1)) +
      leg (z.2.1, both cubic cubic true (z.1, z.2.2)) ∧ (leg (z.1, both cubic cubic false z.2) +
      leg (z.2.2, both cubic cubic false (z.2.1, z.1)) + leg (z.2.1, both cubic cubic true (z.1, z.2.2)) = 0 →
        lg z.1.1 + lg z.2.1.1 = lg z.1.2 + lg z.2.1.2) := by
    have a := (Measure.quasiMeasurePreserving_fst (μ := π) (ν := π.prod π)).ae n
    have q := (Measure.quasiMeasurePreserving_fst (μ := π) (ν := π)).ae n
    have q' := (Measure.quasiMeasurePreserving_snd (μ := π) (ν := π)).ae n
    have b := (Measure.quasiMeasurePreserving_snd (μ := π) (ν := π.prod π)).ae (q.and q')
    filter_upwards [a, b] with ⟨⟨a, a'⟩, ⟨⟨y, y'⟩, ⟨b, b'⟩⟩⟩ ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ ⟨⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩,
        ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩⟩
    have pa := ENNReal.toReal_pos a1 a2
    have pa' := ENNReal.toReal_pos a3 a4
    have py := ENNReal.toReal_pos y1 y2
    have py' := ENNReal.toReal_pos y3 y4
    have V := vertex pa (ENNReal.toReal_pos b1 b2) py pa' (ENNReal.toReal_pos b3 b4) py'
    simp only [leg, both, cubic, fl, lg, ↓reduceIte, Bool.false_eq_true, har_real y1 y2 b2,
        har_real y3 y4 b4, har_real y1 y2 a2,
      har_real y3 y4 a4, ENNReal.toReal_add a2 b2, ENNReal.toReal_add a4 b4] at V ⊢
    refine ⟨V.1, fun h => ?_⟩
    rw [← Real.log_mul pa.ne' py.ne', ← Real.log_mul pa'.ne' py'.ne', (V.2 h).1]
  have zero := (integral_eq_zero_iff_of_nonneg_ae (key.mono fun z h => h.1) I).1 Z
  have two : ∀ᵐ a ∂π, ∀ᵐ y ∂π, lg a.1 + lg y.1 = lg a.2 + lg y.2 := by
    have r : ∀ᵐ z ∂π.prod (π.prod π), lg z.1.1 + lg z.2.1.1 = lg z.1.2 + lg z.2.1.2 := by
      filter_upwards [key, zero] with z k h using k.2 h
    filter_upwards [Measure.ae_ae_of_ae_prod r] with a ha
    filter_upwards [Measure.ae_ae_of_ae_prod ha] with y hy
    exact hy.exists.choose_spec
  have eq : ∀ᵐ z ∂π, z.1 = z.2 := by
    obtain ⟨a, ha⟩ := two.exists
    obtain ⟨b, hb, hb'⟩ := (two.and ha).exists
    filter_upwards [ha, hb, n] with y k k' ⟨⟨n1, n2⟩, ⟨n3, n4⟩⟩
    have l : lg y.1 = lg y.2 := by linarith
    have := Real.log_injOn_pos (ENNReal.toReal_pos n1 n2) (ENNReal.toReal_pos n3 n4) l
    exact (ENNReal.toReal_eq_toReal_iff' n2 n4).1 this
  rw [← e, ← e']
  exact Measure.map_congr eq

end SparseLaw.Slightly
