module

public import SparseLaw.Slightly.Fixed
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.DiracProba

@[expose] public section


/-! # Weak limits of fixed laws

On the compact space [0,∞] the two operations of the recursion are continuous, and so is multiplication by a
factor in (0,∞). So a weak limit of fixed laws solves the same equation (`recursion_limit`). It can have
atoms at zero and at infinity, but only with three pairs of masses (`limit_atoms`): (0,0), (1,0) or
(2/3,1/3). -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly

/-- Weak convergence on [0,∞]. -/
def WeakTo (ν : ℕ → Measure ℝ≥0∞) (ν' : Measure ℝ≥0∞) : Prop :=
  ∀ f : ℝ≥0∞ → ℝ, Continuous f → Tendsto (fun n => ∫ X, f X ∂ν n) atTop (𝓝 (∫ X, f X ∂ν'))

variable {c : ℝ} {ν : Measure ℝ≥0∞} {νs : ℕ → Measure ℝ≥0∞} {cs : ℕ → ℝ}

lemma WeakTo.comp (h : WeakTo νs ν) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : WeakTo (fun n => νs (φ n)) ν :=
  fun f hf => (h f hf).comp hφ

/-- A law as a point of the space of laws. -/
def toP {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [h : IsProbabilityMeasure ν] : ProbabilityMeasure α := ⟨ν, h⟩

lemma weak_iff [∀ n, IsProbabilityMeasure (νs n)] [IsProbabilityMeasure ν] : WeakTo νs ν ↔
    Tendsto (fun n => toP (νs n)) atTop (𝓝 (toP ν)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  exact ⟨fun h f => h f f.continuous, fun h f hf => h (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)⟩

/-- A sequence of laws on [0,∞] has a weak limit point. -/
lemma weak_subseq (νs : ℕ → Measure ℝ≥0∞) [∀ n, IsProbabilityMeasure (νs n)] :
    ∃ ν, IsProbabilityMeasure ν ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ WeakTo (fun n => νs (φ n)) ν := by
  obtain ⟨R, φ, hφ, h⟩ := CompactSpace.tendsto_subseq fun n => toP (νs n)
  exact ⟨R, inferInstance, φ, hφ, weak_iff.2 h⟩

lemma grow_cont : Continuous fun z : ℝ × ℝ => grow z.1 z.2 :=
  ENNReal.continuous_ofReal.comp (by fun_prop)

lemma har_cont : Continuous fun z : ℝ≥0∞ × ℝ≥0∞ => har z.1 z.2 := (continuous_fst.inv.add continuous_snd).inv

/-- The recursion is jointly continuous. -/
lemma step_cont {g : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞} (hg : Continuous g) :
    Continuous fun z : ℝ × (ℝ × (ℝ≥0∞ × ℝ≥0∞)) => grow z.1 z.2.1 * g z.2.2 := by
  rw [continuous_iff_continuousAt]
  intro z
  exact ENNReal.Tendsto.mul
      (grow_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousAt
      (.inl grow_ne_zero)
    (hg.comp (continuous_snd.comp continuous_snd)).continuousAt (.inr grow_ne_top)

lemma step_cont' (c : ℝ) {g : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞} (hg : Continuous g) :
    Continuous fun z : ℝ × (ℝ≥0∞ × ℝ≥0∞) => grow c z.1 * g z.2 := by
  have g1 : Continuous (grow c) := ENNReal.continuous_ofReal.comp (by fun_prop)
  rw [continuous_iff_continuousAt]
  intro z
  exact ENNReal.Tendsto.mul (g1.comp continuous_fst).continuousAt (.inl grow_ne_zero)
      (hg.comp continuous_snd).continuousAt
    (.inr grow_ne_top)

/-- The mean of f after one step. -/
def next (c : ℝ) (ν : Measure ℝ≥0∞) (f : ℝ≥0∞ → ℝ) : ℝ :=
  1/3 * ∫ z, f (grow c z.1 * (z.2.1 + z.2.2)) ∂expo.prod (ν.prod ν) +
    2/3 * ∫ z, f (grow c z.1 * har z.2.1 z.2.2) ∂expo.prod (ν.prod ν)

/-- One step in terms of integrals. -/
lemma next_eq [IsProbabilityMeasure ν] {f : ℝ≥0∞ → ℝ} (hf : Continuous f) :
    ∫ X, f X ∂(expo.prod (mix ν)).map (fun z => grow c z.1 * z.2) = next c ν f := by
  have as : Continuous fun z : ℝ≥0∞ × ℝ≥0∞ => z.1 + z.2 := by fun_prop
  have ms : Continuous fun z : ℝ × (ℝ≥0∞ × ℝ≥0∞) => f (grow c z.1 * (z.2.1 + z.2.2)) :=
    hf.comp (step_cont' c as)
  have mh : Continuous fun z : ℝ × (ℝ≥0∞ × ℝ≥0∞) => f (grow c z.1 * har z.2.1 z.2.2) :=
    hf.comp (step_cont' c har_cont)
  obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
  have b X : ‖f X‖ ≤ C := hC _ ⟨X, rfl⟩
  have i {α : Type} [MeasurableSpace α] {m : Measure α} [IsFiniteMeasure m] {g : α → ℝ≥0∞}
      (hg : Measurable g) :
      Integrable (fun a => f (g a)) m :=
          .of_bound (hf.measurable.comp hg).aestronglyMeasurable C (.of_forall fun _ => b _)
  have i1 : Integrable (fun z : ℝ × (ℝ≥0∞ × ℝ≥0∞) => f (grow c z.1 * (z.2.1 + z.2.2)))
      (expo.prod (ν.prod ν)) :=
    .of_bound ms.aestronglyMeasurable C (.of_forall fun _ => b _)
  have i2 : Integrable (fun z : ℝ × (ℝ≥0∞ × ℝ≥0∞) => f (grow c z.1 * har z.2.1 z.2.2))
      (expo.prod (ν.prod ν)) :=
    .of_bound mh.aestronglyMeasurable C (.of_forall fun _ => b _)
  rw [integral_map step_meas.aemeasurable hf.aestronglyMeasurable, integral_prod _ (i step_meas), next,
      integral_prod _ i1,
    integral_prod _ i2, ← integral_const_mul, ← integral_const_mul, ← integral_add
        (i1.integral_prod_left.const_mul _)
      (i2.integral_prod_left.const_mul _)]
  refine integral_congr_ae (.of_forall fun s => ?_)
  have m : Measurable fun X => grow c s * X := measurable_id.const_mul _
  exact mix_integral (hf.measurable.comp m) (i (m.comp add_meas)) (i (m.comp har_meas))

/-- The step is weakly continuous. -/
lemma next_limit [∀ n, IsProbabilityMeasure (νs n)] [IsProbabilityMeasure ν] (hc : Tendsto cs atTop (𝓝 c))
    (h : WeakTo νs ν)
    {f : ℝ≥0∞ → ℝ} (hf : Continuous f) : Tendsto (fun n => next (cs n) (νs n) f) atTop (𝓝 (next c ν f)) := by
  obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
  have key {g : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞} (hg : Continuous g) :
      Tendsto (fun n => ∫ z, f (grow (cs n) z.1 * g z.2) ∂expo.prod ((νs n).prod (νs n))) atTop
        (𝓝 (∫ z, f (grow c z.1 * g z.2) ∂expo.prod (ν.prod ν))) := by
    let F : BoundedContinuousFunction (ℝ × (ℝ × (ℝ≥0∞ × ℝ≥0∞))) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun z => f (grow z.1 z.2.1 * g z.2.2))
          (hf.comp (step_cont hg)) C
        fun z => hC _ ⟨_, rfl⟩
    have T := weak_iff.1 h
    have T2 := (ProbabilityMeasure.continuous_prod.tendsto _).comp (T.prodMk_nhds T)
    have T3 := (ProbabilityMeasure.continuous_prod.tendsto _).comp
      ((tendsto_const_nhds (x := toP expo)).prodMk_nhds T2)
    have T4 := (ProbabilityMeasure.continuous_prod.tendsto _).comp
        (((continuous_diracProba.tendsto c).comp hc).prodMk_nhds T3)
    have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 T4 F
    have e (c : ℝ) (m : Measure ℝ≥0∞) [IsProbabilityMeasure m] : ∫ z, F z ∂(Measure.dirac c).prod
        (expo.prod (m.prod m)) =
        ∫ z, f (grow c z.1 * g z.2) ∂expo.prod (m.prod m) := by
      rw [Measure.dirac_prod, integral_map (by fun_prop) F.continuous.aestronglyMeasurable]
      rfl
    have E := e c ν
    rw [← E]
    exact this.congr fun n => e (cs n) (νs n)
  exact ((key (by fun_prop : Continuous fun z : ℝ≥0∞ × ℝ≥0∞ => z.1 + z.2)).const_mul _).add
      ((key har_cont).const_mul _)

/-- A weak limit of fixed laws solves the recursion. -/
theorem recursion_limit [IsProbabilityMeasure ν] (h : ∀ n, Fixed (cs n) (νs n)) (hc : Tendsto cs atTop (𝓝 c))
    (hν : WeakTo νs ν) : (expo.prod (mix ν)).map (fun z => grow c z.1 * z.2) = ν := by
  have p n := (h n).prob
  have : IsProbabilityMeasure ((expo.prod (mix ν)).map fun z => grow c z.1 * z.2) :=
    (Measure.isProbabilityMeasure_map_iff step_meas.aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [next_eq f.continuous]
  refine tendsto_nhds_unique (next_limit hc hν f.continuous) ((hν f f.continuous).congr fun n => ?_)
  rw [← next_eq f.continuous, (h n).eq]

/-- The atoms of a solution at zero and at infinity. -/
theorem limit_atoms [IsProbabilityMeasure ν] (h : (expo.prod (mix ν)).map (fun z => grow c z.1 * z.2) = ν) :
    (ν {0} = 0 ∧ ν {∞} = 0) ∨ ν.real {0} = 1 ∨ (ν.real {0} = 2/3 ∧ ν.real {∞} = 1/3) := by
  have S {A : Set ℝ≥0∞} (mA : MeasurableSet A) (hA : ∀ s X, grow c s * X ∈ A ↔ X ∈ A) : ν.real A =
      1/3 * (ν.prod ν).real {z | z.1 + z.2 ∈ A} + 2/3 * (ν.prod ν).real {z | har z.1 z.2 ∈ A} := by
    have e : (fun z : ℝ × ℝ≥0∞ => grow c z.1 * z.2) ⁻¹' A = univ ×ˢ A := by ext z; simp [hA]
    conv_lhs => rw [← h]
    rw [Measure.real, Measure.map_apply step_meas mA, e, Measure.prod_prod, measure_univ, one_mul, mix,
        add_apply, smul_apply,
      smul_apply, Measure.map_apply add_meas mA, Measure.map_apply har_meas mA, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (by finiteness)
          (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    rfl
  have m0 : MeasurableSet ({0} : Set ℝ≥0∞) := measurableSet_singleton _
  have m1 : MeasurableSet ({∞} : Set ℝ≥0∞) := measurableSet_singleton _
  have P := S m1 fun s X => by simp [ENNReal.mul_eq_top, grow_ne_zero, grow_ne_top]
  have N := S m0 fun s X => by simp [grow_ne_zero]
  have e1 : {z : ℝ≥0∞ × ℝ≥0∞ | z.1 + z.2 ∈ ({∞} : Set ℝ≥0∞)} = ({∞}ᶜ ×ˢ {∞}ᶜ)ᶜ := by ext z; simp; tauto
  have e2 : {z : ℝ≥0∞ × ℝ≥0∞ | har z.1 z.2 ∈ ({∞} : Set ℝ≥0∞)} = {∞} ×ˢ {0} := by
    ext z; simp [har, -singleton_prod_singleton]
  have e3 : {z : ℝ≥0∞ × ℝ≥0∞ | z.1 + z.2 ∈ ({0} : Set ℝ≥0∞)} = {0} ×ˢ {0} := by
      ext z; simp [-singleton_prod_singleton]
  have e4 : {z : ℝ≥0∞ × ℝ≥0∞ | har z.1 z.2 ∈ ({0} : Set ℝ≥0∞)} = ({0}ᶜ ×ˢ {∞}ᶜ)ᶜ := by
      ext z; simp [har]; tauto
  rw [e1, e2, measureReal_compl (m1.compl.prod m1.compl), measureReal_prod_prod, measureReal_prod_prod,
      measureReal_compl m1,
    probReal_univ, probReal_univ] at P
  rw [e3, e4, measureReal_compl (m0.compl.prod m1.compl), measureReal_prod_prod, measureReal_prod_prod,
      measureReal_compl m1,
    measureReal_compl m0, probReal_univ, probReal_univ] at N
  have le : ν.real {0} + ν.real {∞} ≤ 1 := by
    rw [← measureReal_union (by simp) m1]; exact measureReal_le_one
  set p := ν.real {∞} with hp
  set n := ν.real {0} with hn
  have p0 : 0 ≤ p := measureReal_nonneg
  have n0 : 0 ≤ n := measureReal_nonneg
  have z {A : Set ℝ≥0∞} (h : ν.real A = 0) : ν A = 0 := by
      simpa [Measure.real, ENNReal.toReal_eq_zero_iff] using h
  have P' : p * (1 + p - 2*n) = 0 := by linarith
  rcases mul_eq_zero.1 P' with e | e
  · rw [e] at N
    have : n * (n - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with f | f
    · exact .inl ⟨z f, z e⟩
    · exact .inr (.inl (by linarith))
  · have pe : p = 2*n - 1 := by linarith
    rw [pe] at N
    have : (n - 1) * (3*n - 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with f | f
    · exact .inr (.inl (by linarith))
    · exact .inr (.inr ⟨by linarith, by linarith⟩)

end SparseLaw.Slightly
