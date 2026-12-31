module

public import Mathlib.Probability.Kernel.Representation
public import SparseLaw.Tree.Moments
public import Mathlib.Probability.CDF

@[expose] public section


/-! Every law is the law of a function on the plain Poisson tree.

An environment is a sequence of iid Poisson counts. Since d > 0 no single environment has positive
probability (`poisson_singleton`), so the distribution function of a real encoding of the environment
is uniform on [0,1] (`cdf_uniform`). Any law on a standard Borel space is an image of the uniform law.
Together this gives `exists_on_tree`.

Statements about solutions in law thus become statements about functions on one fixed tree, without
auxiliary marks. A function X with law a is said to realize a (`Realizes`), and its child sums realize
the Poisson mixture of a (`Realizes.input`). -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal unitInterval
noncomputable section
namespace SparseLaw.EdgeLaw
open PoissonLaw PoissonMoments Stationary.Tree AmplitudeEdge

/-- The Poisson tree has no atoms. -/
lemma poisson_singleton {d : ℝ≥0} (hd : 0 < (d:ℝ)) (w : Env) : poisson d {w} = 0 := by
  let p := poissonMeasure d
  have pos (k : ℕ) : p {k} ≠ 0 := by
    rw [poissonMeasure_singleton_eq]; unfold poissonWeight; positivity
  let c := max (p {0}) (p {0}ᶜ)
  have c1 : c < 1 := by
    refine max_lt (prob_le_one.lt_of_ne fun h => ?_) (prob_le_one.lt_of_ne fun h => ?_)
    · exact pos 1 (measure_mono_null (by simp) ((prob_compl_eq_zero_iff (.singleton 0)).mpr h))
    · exact pos 0 ((prob_compl_eq_one_iff (.singleton 0)).mp h)
  have le (k : ℕ) : p {k} ≤ c := by
    rcases eq_or_ne k 0 with rfl | h
    · exact le_max_left _ _
    · exact (measure_mono (by simpa using h.symm)).trans (le_max_right _ _)
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one c1) fun n => ?_)
    zero_le
  calc poisson d {w} ≤ poisson d (Set.pi (Finset.range n) fun i => {w i}) :=
        measure_mono (by simp [Set.mem_pi])
    _ = ∏ i ∈ Finset.range n, p {w i} := Measure.infinitePi_pi _ fun _ _ => .singleton _
    _ ≤ c^n := by simpa using Finset.prod_le_prod (s := Finset.range n) fun i _ => le (w i)

/-- The distribution function as a map to the unit interval. -/
def cdfMap (μ : Measure ℝ) (x : ℝ) : I := ⟨cdf μ x, cdf_nonneg μ x, cdf_le_one μ x⟩

/-- The distribution function of a law without atoms maps it to the uniform law. -/
lemma cdf_uniform (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ∀ x, μ {x} = 0) :
    MeasurePreserving (cdfMap μ) μ volume := by
  let F := cdf μ
  have mF : Measurable (cdfMap μ) := F.mono.measurable.subtype_mk
  have cont : Continuous F := continuous_iff_continuousAt.mpr fun x => by
    refine F.mono.continuousAt_iff_leftLim_eq_rightLim.mpr ?_
    have := h x
    rw [← measure_cdf μ, StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at this
    rw [F.rightLim_eq]
    exact le_antisymm (F.mono.leftLim_le le_rfl) (by linarith)
  have : IsProbabilityMeasure (μ.map (cdfMap μ)) := inferInstance
  refine ⟨mF, Measure.ext_of_Iic _ _ fun u => ?_⟩
  rw [Measure.map_apply mF measurableSet_Iic, unitInterval.volume_Iic]
  change μ {x | F x ≤ u} = _
  rcases u.2.2.eq_or_lt with e | u1
  · rw [e]; simp [show {x | F x ≤ 1} = univ from eq_univ_of_forall (cdf_le_one μ)]
  obtain ⟨M, hM⟩ := ((tendsto_cdf_atTop μ).eventually_const_lt u1).exists
  have bdd : BddAbove {x | F x ≤ u} := ⟨M, fun x hx => (F.mono.reflect_lt (hx.trans_lt hM)).le⟩
  rcases {x | F x ≤ u}.eq_empty_or_nonempty with e | ⟨z, hz⟩
  · have : (u:ℝ) ≤ 0 := ge_of_tendsto' (tendsto_cdf_atBot μ) fun x =>
      (not_le.mp (eq_empty_iff_forall_notMem.mp e x)).le
    rw [e, measure_empty, ENNReal.ofReal_of_nonpos this]
  -- the set {F ≤ u} is a closed half line (-∞, b] with F b = u
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge cont ⟨z, hz⟩ ⟨M, hM.le⟩
  have b : F (sSup {x | F x ≤ u}) ≤ u := (isClosed_le cont continuous_const).csSup_mem ⟨z, hz⟩ bdd
  rw [show {x | F x ≤ u} = Iic (sSup {x | F x ≤ u}) from Set.ext fun y =>
    ⟨fun h => le_csSup bdd h, fun h => (F.mono h).trans b⟩, ← ofReal_cdf]
  exact congrArg _ (le_antisymm b (hx.symm.trans_le (F.mono (le_csSup bdd hx.le))))

/-- Every law on a standard Borel space is the law of a function on the Poisson tree. -/
theorem exists_on_tree {d : ℝ≥0} (hd : 0 < (d:ℝ)) {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsProbabilityMeasure ν] :
    ∃ X : Env → E, MeasurePreserving X (poisson d) ν := by
  have me := measurableEmbedding_embeddingReal Env
  obtain ⟨f, mf, e⟩ := ν.exists_measurable_map_eq
  refine ⟨_, (⟨mf, e⟩ : MeasurePreserving f volume ν).comp ((cdf_uniform _ fun x => ?_).comp
    (me.measurable.measurePreserving (poisson d)))⟩
  rw [me.map_apply]
  rcases (Set.subsingleton_singleton.preimage me.injective).eq_empty_or_singleton with e | ⟨w, e⟩
  · rw [e, measure_empty]
  · rw [e, poisson_singleton hd]

/-- X is a function on the Poisson tree with law a. -/
abbrev Realizes (d : ℝ≥0) (a : RealLaw) (X : Env → ℝ) := MeasurePreserving X (poisson d) a.law

/-- The shifted child sums of all realizations have the same law. -/
lemma Realizes.input {d : ℝ≥0} {a : RealLaw} {X : Env → ℝ} (R : Realizes d a X) (τ : ℝ) (b : Bool) :
    Realizes d (mixture d τ a) (fun w => τ + side d b X w) := by
  obtain ⟨ν, _⟩ := a
  obtain ⟨mX, rfl⟩ := R
  exact ⟨(measurable_side mX).const_add τ, (congrArg (Measure.map · _)
    (funext fun w => (branchInput_side τ X w).symm)).trans (input_law τ mX b)⟩

/-- A mean can be computed under the image law. -/
lemma mean_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {f : α → β} (P : MeasurePreserving f μ ν) {g : β → ℝ} (mg : Measurable g) {m : ℝ} :
    Mean μ (fun x => g (f x)) m ↔ Mean ν g m := by
  have i := integrable_map_measure (μ := μ) mg.aestronglyMeasurable P.aemeasurable
  have e := integral_map (μ := μ) P.aemeasurable mg.aestronglyMeasurable
  rw [P.map_eq] at i e
  exact ⟨fun h => ⟨i.mpr h.int, e.trans h.eq⟩, fun h => ⟨i.mp h.int, e.symm.trans h.eq⟩⟩

end SparseLaw.EdgeLaw
