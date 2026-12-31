module

public import SparseLaw.Slightly.Coupling

@[expose] public section


/-! # Coupled recursions on the cubic tree

A recursion of the type considered here has two operations u₁, u₀ on [0,∞]. With probability 1/3 the
operation is u₁ and with probability 2/3 it is u₀. Then the value grows by the factor exp(c S/3), where S is
exponential with mean one. For the laws of `Fixed` the operations are x + y and 1/(1/x + y).

Take two such recursions with the same choices and the same S. A law π of pairs is fixed (`Pair`) if π is
the law of (exp(c S/3) O, exp(c' S/3) O'), where (O, O') has the law `mix2 u v π` of the pair before the
growth. Two fixed laws always have such a coupling (`exists_pair`). -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly

/-- A pair of points in [0,∞]. -/
abbrev Two := ℝ≥0∞ × ℝ≥0∞

/-- The mixture of the two operations. -/
def mix1 (u : Bool → Two → ℝ≥0∞) (ν : Measure ℝ≥0∞) : Measure ℝ≥0∞ :=
  ENNReal.ofReal (1/3) • (ν.prod ν).map (u true) + ENNReal.ofReal (2/3) • (ν.prod ν).map (u false)

/-- Both recursions with the same operation. -/
def both (u v : Bool → Two → ℝ≥0∞) (b : Bool) (z : Two × Two) : Two :=
    (u b (z.1.1, z.2.1), v b (z.1.2, z.2.2))

/-- The law of the pair before the growth. -/
def mix2 (u v : Bool → Two → ℝ≥0∞) (π : Measure Two) : Measure Two :=
  ENNReal.ofReal (1/3) • (π.prod π).map (both u v true) + ENNReal.ofReal (2/3) • (π.prod π).map
      (both u v false)

/-- Growth of a pair. -/
def lift2 (c c' : ℝ) (z : ℝ × Two) : Two := (grow c z.1 * z.2.1, grow c' z.1 * z.2.2)

/-- A law of pairs that is fixed by the two recursions. -/
structure Pair (c c' : ℝ) (u v : Bool → Two → ℝ≥0∞) (π : Measure Two) : Prop where
  prob : IsProbabilityMeasure π
  eq : (expo.prod (mix2 u v π)).map (lift2 c c') = π

/-- The label of a vertex: the operation, and the length S. -/
private def coin : Measure Bool :=
    ENNReal.ofReal (1/3) • Measure.dirac true + ENNReal.ofReal (2/3) • Measure.dirac false

lemma third_add : ENNReal.ofReal (1/3) + ENNReal.ofReal (2/3) = 1 := by
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- The image of a mixture. -/
lemma map_two {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ρ ρ' : Measure α} {F : α → β}
    (hF : Measurable F) (a b : ℝ≥0∞) :
    (a • ρ + b • ρ').map F = a • ρ.map F + b • ρ'.map F := by
  rw [Measure.map_add _ _ hF, Measure.map_smul _ hF.aemeasurable, Measure.map_smul _ hF.aemeasurable]

private instance : IsProbabilityMeasure coin := ⟨by
  rw [coin, add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one, third_add]⟩

private lemma coin_prod {α : Type*} [MeasurableSpace α] (ρ : Measure α) [SFinite ρ] : coin.prod ρ =
    ENNReal.ofReal (1/3) • ρ.map (Prod.mk true) + ENNReal.ofReal (2/3) • ρ.map (Prod.mk false) := by
  rw [coin, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left, Measure.dirac_prod,
      Measure.dirac_prod]

/-- One step with a label. -/
private def act (c : ℝ) (u : Bool → Two → ℝ≥0∞) (z : (Bool × ℝ) × Two) : ℝ≥0∞ := grow c z.1.2 * u z.1.1 z.2

/-- A map that depends on the operation, as a mixture. -/
private lemma map_label {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ρ : Measure α} [SFinite ρ]
    {F : (Bool × ℝ) × α → β} (hF : Measurable F) : ((coin.prod expo).prod ρ).map F =
      ENNReal.ofReal (1/3) • (expo.prod ρ).map (fun z => F ((true, z.1), z.2)) +
        ENNReal.ofReal (2/3) • (expo.prod ρ).map (fun z => F ((false, z.1), z.2)) := by
  have a := ((measurePreserving_prodAssoc coin expo ρ).symm _).map_eq
  have ma : Measurable (MeasurableEquiv.prodAssoc (α := Bool) (β := ℝ) (γ := α)).symm :=
      MeasurableEquiv.measurable _
  rw [← a, Measure.map_map hF ma, coin_prod, map_two (hF.comp ma),
    Measure.map_map (hF.comp ma) measurable_prodMk_left, Measure.map_map (hF.comp ma) measurable_prodMk_left]
  rfl

variable {c c' : ℝ} {u v : Bool → Two → ℝ≥0∞} {ν ν' : Measure ℝ≥0∞} {π : Measure Two}

lemma both_meas (mu : ∀ b, Measurable (u b)) (mv : ∀ b, Measurable (v b)) (b : Bool) : Measurable
    (both u v b) :=
  ((mu b).comp (by fun_prop)).prodMk ((mv b).comp (by fun_prop))

lemma lift2_meas : Measurable (lift2 c c') :=
  ((grow_meas.comp measurable_fst).mul measurable_snd.fst).prodMk
      ((grow_meas.comp measurable_fst).mul measurable_snd.snd)

private lemma act_meas (mu : ∀ b, Measurable (u b)) : Measurable (act c u) := by
  have m : Measurable fun z : (Bool × ℝ) × Two => u z.1.1 z.2 := by
    have : Measurable fun z : Bool × Two => u z.1 z.2 := measurable_from_prod_countable_right mu
    exact this.comp (by fun_prop : Measurable fun z : (Bool × ℝ) × Two => (z.1.1, z.2))
  exact (grow_meas.comp measurable_fst.snd).mul m

private lemma act_fix [IsProbabilityMeasure ν] (mu : ∀ b, Measurable (u b))
    (h : (expo.prod (mix1 u ν)).map (fun z => grow c z.1 * z.2) = ν) :
    ((coin.prod expo).prod (ν.prod ν)).map (act c u) = ν := by
  have e (b : Bool) : (expo.prod ((ν.prod ν).map (u b))).map (fun z => grow c z.1 * z.2) =
      (expo.prod (ν.prod ν)).map fun z => act c u ((b, z.1), z.2) := by
    have := Measure.map_prod_map expo (ν.prod ν) measurable_id (mu b)
    rw [Measure.map_id] at this
    rw [this, Measure.map_map step_meas (measurable_id.prodMap (mu b))]
    rfl
  rw [map_label (act_meas mu), ← e, ← e]
  conv_rhs => rw [← h, mix1, Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right,
    map_two step_meas]

private lemma act_joint [IsProbabilityMeasure π] (mu : ∀ b, Measurable (u b)) (mv : ∀ b, Measurable (v b)) :
    joint (coin.prod expo) (act c u) (act c' v) π = (expo.prod (mix2 u v π)).map (lift2 c c') := by
  have e (b : Bool) : (expo.prod ((π.prod π).map (both u v b))).map (lift2 c c') =
      (expo.prod (π.prod π)).map fun z => lift2 c c' (z.1, both u v b z.2) := by
    have := Measure.map_prod_map expo (π.prod π) measurable_id (both_meas mu mv b)
    rw [Measure.map_id] at this
    rw [this, Measure.map_map lift2_meas (measurable_id.prodMap (both_meas mu mv b))]
    rfl
  rw [joint, map_label (joint_meas _ _ (act_meas mu) (act_meas mv)), mix2, Measure.prod_add,
      Measure.prod_smul_right,
    Measure.prod_smul_right, map_two lift2_meas, e, e]
  rfl

private lemma act_cont_ae
    (cu : ∀ b, ∀ᵐ z ∂ν.prod ν, ContinuousAt (u b) z) (l : Bool × ℝ) :
    ∀ᵐ z ∂ν.prod ν, ContinuousAt (fun w => act c u (l,w)) z := by
  filter_upwards [cu l.1] with z h
  exact (ENNReal.continuous_const_mul (a := grow c l.2) grow_ne_top).continuousAt.comp h

/-- The operations need be continuous only almost surely for their own input laws. -/
theorem exists_pair_ae [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (mu : ∀ b, Measurable (u b)) (mv : ∀ b, Measurable (v b))
    (cu : ∀ b, ∀ᵐ z ∂ν.prod ν, ContinuousAt (u b) z)
    (cv : ∀ b, ∀ᵐ z ∂ν'.prod ν', ContinuousAt (v b) z)
    (h : (expo.prod (mix1 u ν)).map (fun z => grow c z.1 * z.2) = ν)
    (h' : (expo.prod (mix1 v ν')).map (fun z => grow c' z.1 * z.2) = ν') :
    ∃ π, Pair c c' u v π ∧ π.map Prod.fst = ν ∧ π.map Prod.snd = ν' := by
  have f := act_fix mu h
  have f' := act_fix mv h'
  obtain ⟨π, pr, a, b, e⟩ := exists_coupling_ae (m := coin.prod expo) (t := act c u) (t' := act c' v) (ν := ν)
      (ν' := ν')
    (act_meas mu) (act_meas mv) (act_cont_ae cu) (act_cont_ae cv) f f'
  rw [act_joint mu mv] at e
  exact ⟨π, ⟨pr, e⟩, a, b⟩

/-- **Two fixed laws have a fixed coupling.** -/
theorem exists_pair [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] (cu : ∀ b, Continuous (u b))
    (cv : ∀ b, Continuous (v b))
    (h : (expo.prod (mix1 u ν)).map (fun z => grow c z.1 * z.2) = ν)
    (h' : (expo.prod (mix1 v ν')).map (fun z => grow c' z.1 * z.2) = ν') :
    ∃ π, Pair c c' u v π ∧ π.map Prod.fst = ν ∧ π.map Prod.snd = ν' := by
  exact exists_pair_ae (fun b => (cu b).measurable) (fun b => (cv b).measurable)
    (fun b => .of_forall fun _ => (cu b).continuousAt)
    (fun b => .of_forall fun _ => (cv b).continuousAt) h h'

end SparseLaw.Slightly
