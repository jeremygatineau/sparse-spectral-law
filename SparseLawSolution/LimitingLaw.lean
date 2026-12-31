module

public import SparseLawSolution.LimitingLaw.Definitions
public import SparseLaw.Slope.LimitLaw
public import SparseLaw.Agenda.GiantSize

@[expose] public section

/-!
# Proof of the statements in `SparseLawChallenge.LimitingLaw`

The definitions are in `SparseLawSolution.LimitingLaw.Definitions`. The library `SparseLaw` works with
the eigenvalues of `A` itself, with the law `LimitLaw.law d` of Coste and Zhu's theorem, and with laws on
`[0,∞]` for the critical equation. The lemmas below carry its theorems over.
-/

noncomputable section
namespace SparseLaw.LimitingLaw
open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics
open scoped NNReal ENNReal ContDiff BoundedContinuousFunction
open SpectralEdge (ModelEdge.Weak ModelEdge.average ModelEdge.average_roots ModelEdge.real_tests)

variable {d : ℝ≥0} {n : ℕ}

/-! ### The random graph and the limiting law -/

lemma graphLaw_eq (d : ℝ≥0) (n : ℕ) : graphLaw d n = SpectralEdge.Bernoulli.law d n := by
  have p : SpectralEdge.Bernoulli.prob d n = (edgeProb d n : ℝ) := by
    simp only [SpectralEdge.Bernoulli.prob, edgeProb, NNReal.coe_min, NNReal.coe_div,
      NNReal.coe_natCast, NNReal.coe_one]
    rw [min_comm, max_eq_right (by positivity)]
  unfold graphLaw SpectralEdge.Bernoulli.law SpectralEdge.Bernoulli.bit
  rw [p, ENNReal.ofReal_sub _ (edgeProb d n).coe_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]

lemma adjacency_eq (A : Graph n) : adjacency A = SpectralEdge.Bernoulli.matrix A := rfl

lemma spectralMean_eq (A : Graph n) (f : ℂ → ℝ) :
    spectralMean d A f = ModelEdge.average (fun z => f (z / (√(d : ℝ) : ℝ))) A :=
  (ModelEdge.average_roots _ A).symm

/-- The law of the eigenvalues of `A` from that of the eigenvalues of `A/√d`. -/
def unscaled (d : ℝ≥0) (μ : ProbabilityMeasure ℂ) : Measure ℂ :=
  (μ : Measure ℂ).map fun z => z * (√(d : ℝ) : ℝ)

instance (μ : ProbabilityMeasure ℂ) : IsProbabilityMeasure (unscaled d μ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

lemma root_ne (hd : 0 < d) : ((√(d : ℝ) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hd)).ne'

lemma normalized_unscaled (hd : 0 < d) (μ : ProbabilityMeasure ℂ) :
    PlanarEdge.normalized d (unscaled d μ) = μ := by
  rw [PlanarEdge.normalized, unscaled, Measure.map_map (by fun_prop) (by fun_prop)]
  have : (fun z : ℂ => z / (√(d : ℝ) : ℝ)) ∘ (fun z => z * (√(d : ℝ) : ℝ)) = id := by
    funext z; simp [root_ne hd]
  rw [this, Measure.map_id]

lemma tendsto_real_iff {s : (n : ℕ) → Set (Graph n)} :
    Tendsto (fun n => (graphLaw d n).real (s n)) atTop (𝓝 0) ↔
      Tendsto (fun n => SpectralEdge.Bernoulli.law d n (s n)) atTop (𝓝 0) := by
  simp only [graphLaw_eq, measureReal_def]
  rw [← ENNReal.toReal_zero, ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) ENNReal.zero_ne_top]

lemma weak_of_limit (hd : 0 < d) {μ : ProbabilityMeasure ℂ} (h : IsLimitLaw d μ) :
    ModelEdge.Weak d (unscaled d μ) := by
  intro f cf bf δ hδ
  let g : ℂ →ᵇ ℝ := .ofNormedAddCommGroup (fun z => f (z * (√(d : ℝ) : ℝ))) (by fun_prop) 1
    fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (bf _).1]; exact (bf _).2
  have t := tendsto_real_iff.mp (h g δ hδ)
  refine t.congr fun n => ?_
  have e : ∫ z, f z ∂unscaled d μ = ∫ z, g z ∂(μ : Measure ℂ) :=
    integral_map (by fun_prop) cf.aestronglyMeasurable
  have a (A : Graph n) : spectralMean d A g = ModelEdge.average f A := by
    rw [spectralMean_eq]
    congr 1
    funext z
    exact congrArg f (div_mul_cancel₀ z (root_ne hd))
  simp only [e, a]

lemma limit_of_weak {m : Measure ℂ} [IsProbabilityMeasure m] (h : ModelEdge.Weak d m)
    {μ : ProbabilityMeasure ℂ} (e : (μ : Measure ℂ) = PlanarEdge.normalized d m) : IsLimitLaw d μ := by
  intro f ε hε
  refine tendsto_real_iff.mpr ?_
  have t := ModelEdge.real_tests h (R := ‖f‖ + 1) (by positivity) (fun z => f (z / (√(d : ℝ) : ℝ)))
    (by fun_prop) (fun z => (f.norm_coe_le_norm _).trans (by linarith)) hε
  refine t.congr fun n => ?_
  have i : ∫ z, f z ∂(μ : Measure ℂ) = ∫ z, f (z / (√(d : ℝ) : ℝ)) ∂m := by
    rw [e, PlanarEdge.normalized]
    exact integral_map (by fun_prop) f.continuous.aestronglyMeasurable
  simp only [i, spectralMean_eq]

/-- **Known theorem.** Existence: Sah, Sahasrabudhe, Sawhney, arXiv:2310.17635v2, Theorem 1.1. Lean proof of
existence and uniqueness: Coste, Zhu, `SpectralEdge.Challenge.unique_limit`, PALOMAR-2026-12-18-000135.
The limiting law exists and is unique. -/
theorem limit_law_exists {d : ℝ≥0} (hd : 1 < d) : ∃! μ, IsLimitLaw d μ := by
  have h : 1 < (d : ℝ) := hd
  have p : IsProbabilityMeasure (PlanarEdge.normalized d (LimitLaw.law d)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine ⟨⟨_, p⟩, limit_of_weak (LimitLaw.weak h) rfl, fun ν hν => Subtype.ext ?_⟩
  have e := LimitLaw.eq_law h (weak_of_limit (zero_lt_one.trans hd) hν)
  exact (normalized_unscaled (zero_lt_one.trans hd) ν).symm.trans (congrArg _ e)

/-- Every limiting law is the law of the library, in units of `√d`. -/
lemma unscaled_eq (hd : 1 < d) {μ : ProbabilityMeasure ℂ} (h : IsLimitLaw d μ) :
    unscaled d μ = LimitLaw.law d :=
  LimitLaw.eq_law (show 1 < (d : ℝ) from hd) (weak_of_limit (zero_lt_one.trans hd) h)

lemma normalized_eq (hd : 1 < d) {μ : ProbabilityMeasure ℂ} (h : IsLimitLaw d μ) :
    PlanarEdge.normalized d (LimitLaw.law d) = μ := by
  rw [← unscaled_eq hd h, normalized_unscaled (zero_lt_one.trans hd)]

lemma radial_law (hd : 1 < d) {μ : ProbabilityMeasure ℂ} (h : IsLimitLaw d μ) (q : ℝ) :
    MatrixEdge.radial d (LimitLaw.law d) q = radial μ q := by
  have p : 0 < (d : ℝ) := NNReal.coe_pos.mpr (zero_lt_one.trans hd)
  rw [MatrixEdge.radial_eq p, radial, ← normalized_eq hd h, PlanarEdge.normalized,
    map_measureReal_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
  congr 1
  ext z
  simp only [mem_ofPred_eq, mem_preimage, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow,
    sq_abs, Real.sq_sqrt p.le]

lemma mass_zero (hd : 1 < d) {μ : ProbabilityMeasure ℂ} (h : IsLimitLaw d μ) :
    (LimitLaw.law d).real {0} = (μ : Measure ℂ).real {0} := by
  rw [← unscaled_eq hd h, unscaled, map_measureReal_apply (by fun_prop) (measurableSet_singleton 0)]
  congr 1
  ext z
  simp [root_ne (zero_lt_one.trans hd)]

/-! ### The law at a fixed mean degree -/

/-- **Density.** The law is a point mass at the origin plus a density `f(|z|²)/π` on `0 < |z| < 1`. The
function `f` is positive and smooth on `(0,1]`, with one-sided derivatives at `1`, and
`f(1) = 1 - 1/d`. In particular no circle around the origin has positive mass, and the density has a
positive lower bound at any fixed distance from the origin. Two consequences are known, both by Coste,
Zhu, PALOMAR-2026-12-18-000135: `μ` is invariant under rotations (`rotational_invariance`, also
arXiv:2609.18369v1, Lemma 3), and its support is the closed unit disk (`theorem_one`). -/
theorem density {d : ℝ≥0} (hd : 1 < d) {μ : ProbabilityMeasure ℂ} (hμ : IsLimitLaw d μ) :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Ioc 0 1) ∧ (∀ q ∈ Ioc (0 : ℝ) 1, 0 < f q) ∧ f 1 = 1 - 1 / d ∧
      (μ : Measure ℂ) = (μ : Measure ℂ) {0} • Measure.dirac 0 +
        (volume.restrict {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}).withDensity
          fun z => ENNReal.ofReal (f (‖z‖ ^ 2) / Real.pi) := by
  have h : 1 < (d : ℝ) := hd
  let F := MatrixEdge.radial d (LimitLaw.law d)
  obtain ⟨S, D, one, low⟩ := LimitLaw.density_to_circle h
  have E : EqOn (derivWithin F (Iic 1)) (derivWithin F (Ioc 0 1)) (Ioc 0 1) := fun q hq =>
    (((D q hq).mono Ioc_subset_Iic_self).derivWithin (uniqueDiffOn_Ioc 0 1 q hq)).symm
  refine ⟨derivWithin F (Iic 1), ?_, fun q hq => ?_, one, ?_⟩
  · exact ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Ioc 0 1)).mp S).2.congr E
  · obtain ⟨c, c0, hc⟩ := low q hq.1 hq.2
    exact c0.trans_le (hc q ⟨le_rfl, hq.2⟩)
  · have e := (LimitLaw.smooth_density h).2.2
    rw [normalized_eq hd hμ, mass_zero hd hμ, ofReal_measureReal] at e
    refine e.trans (congrArg _ (withDensity_congr_ae ?_))
    have m : MeasurableSet {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} :=
      .inter (measurableSet_lt (f := fun _ => (0 : ℝ)) measurable_const measurable_norm)
        (measurableSet_lt (g := fun _ => (1 : ℝ)) measurable_norm measurable_const)
    filter_upwards [ae_restrict_mem m] with z hz
    have l : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hz.2 two_ne_zero
    rw [derivWithin_of_mem_nhds (Iic_mem_nhds l)]

/-- **Expansion at the circle.** The mass of the ring `1 - h < |z|² ≤ 1` as `h ↓ 0`. -/
theorem edge_expansion {d : ℝ≥0} (hd : 1 < d) {μ : ProbabilityMeasure ℂ} (hμ : IsLimitLaw d μ) :
    (fun h : ℝ => 1 - radial μ (1 - h) - (((d : ℝ) - 1) / d * h + ((d : ℝ) + 2) / (d * (d + 1)) * h ^ 2 -
        (5 * (d : ℝ) ^ 4 + 18 * d ^ 3 + 28 * d ^ 2 + 26 * d + 13) /
          (d * (d - 1) * (d + 1) ^ 2 * (d ^ 2 + d + 1)) * h ^ 3))
      =O[𝓝[>] 0] fun h => h ^ 4 := by
  obtain ⟨S, a0, a1, a2, a3⟩ := LimitLaw.edge_series (show 1 < (d : ℝ) from hd)
  refine (S 3).congr_left fun h => ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, a0, a1, a2, a3, radial_law hd hμ]
  ring

lemma poissonSum_eq (d : ℝ≥0) (ν : ProbabilityMeasure ℝ) :
    poissonSum d ν = (PoissonLaw.mixture d 0 ⟨ν, inferInstance⟩).law := by
  have m : Measurable fun w : ℕ × (ℕ → ℝ) => (∑ i ∈ Finset.range w.1, w.2 i) / (d : ℝ) :=
    measurable_from_prod_countable_right fun k =>
      ((Finset.range k).measurable_sum (f := fun i (w : ℕ → ℝ) => w i)
        fun i _ => measurable_pi_apply i).div_const _
  ext s hs
  rw [poissonSum, Measure.map_apply m hs, Measure.prod_apply (m hs), lintegral_countable']
  simp only [PoissonLaw.mixture, Measure.sum_apply _ hs, smul_apply, smul_eq_mul]
  refine tsum_congr fun k => ?_
  rw [Measure.map_apply (PoissonLaw.measurable_inputSum d 0 k) hs, mul_comm]
  congr 2
  ext w
  simp [PoissonLaw.inputSum, PoissonMoments.input]

lemma messageLaw_iff {q : ℝ} {ν : ProbabilityMeasure ℝ} :
    IsMessageLaw d q ν ↔ Stationary.Fixed d q 0 ν ∧ (ν : Measure ℝ) ≠ Measure.dirac 0 := by
  constructor
  · rintro ⟨a, b, c⟩
    refine ⟨⟨inferInstance, a, ?_⟩, b⟩
    rw [poissonSum_eq] at c
    exact c
  · rintro ⟨⟨_, a, c⟩, b⟩
    refine ⟨a, b, ?_⟩
    rw [poissonSum_eq]
    exact c

/-- **The equation for the radial law.** For `0 < q < 1` the equation has exactly one nontrivial
solution, and the mass of the disk `|z|² ≤ q` is the mean of `q/(q + U V)`. With a regularization
`η > 0` added to `U` and `V`, the equation and the formula are known: Coste, Zhu, arXiv:2609.18369v1,
Proposition 5 and Lemma 6. -/
theorem radial_equation {d : ℝ≥0} (hd : 1 < d) {μ : ProbabilityMeasure ℂ} (hμ : IsLimitLaw d μ)
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    ∃ ν, (∀ ν', IsMessageLaw d q ν' ↔ ν' = ν) ∧
      radial μ q = ∫ w, q / (q + w.1 * w.2) ∂(poissonSum d ν).prod (poissonSum d ν) := by
  obtain ⟨a, U, e⟩ := LimitLaw.message_law (show 1 < (d : ℝ) from hd) hq
  let ν : ProbabilityMeasure ℝ := ⟨a.law, a.prob⟩
  refine ⟨ν, fun ν' => ?_, ?_⟩
  · rw [messageLaw_iff, U]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  · rw [← radial_law hd hμ, e, poissonSum_eq d ν]
    rfl

/-! ### Zero eigenvalues and cycles -/

lemma count_eq (A : Graph n) :
    (eigenvalues A).countP (· ≠ 0) = (Finset.univ.filter fun i => SpectralEdge.ModelEdge.eig A i ≠ 0).card := by
  rw [eigenvalues, adjacency_eq, ← SpectralEdge.Eigenlists.spectrum_multiset, Multiset.countP_map]
  rfl

lemma packing_eq (A : Graph n) : cyclePacking A = Agenda.packing (Agenda.Edge A) := by
  classical
  unfold cyclePacking Agenda.packing
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsCovered, Agenda.Packed, Agenda.Edge]
  exact exists_congr fun σ => ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
    fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩

/-- **Zero eigenvalues and cycles.** The fraction of nonzero eigenvalues and the largest fraction of
vertices covered by disjoint directed cycles both converge in probability to `1 - μ_d({0})`. -/
theorem nonzero_mass {d : ℝ≥0} (hd : 1 < d) {μ : ProbabilityMeasure ℂ} (hμ : IsLimitLaw d μ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (graphLaw d n).real
      {A | ε < |((eigenvalues A).countP (· ≠ 0) : ℝ) / n - (1 - (μ : Measure ℂ).real {0})|})
        atTop (𝓝 0) ∧
    Tendsto (fun n => (graphLaw d n).real
      {A | ε < |(cyclePacking A : ℝ) / n - (1 - (μ : Measure ℂ).real {0})|}) atTop (𝓝 0) := by
  obtain ⟨p, c, -⟩ := LimitLaw.nonzero_mass (show 1 < (d : ℝ) from hd)
  simp only [graphLaw_eq, count_eq, packing_eq, ← mass_zero hd hμ]
  exact ⟨c ε hε, p ε hε⟩

lemma componentSize_eq (A : Graph n) (i : Fin n) : componentSize A i = (Agenda.component A i).card := by
  unfold componentSize Agenda.component
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- **Known theorem.** Karp, Random Struct. Algorithms 1 (1990) 73-93, doi:10.1002/rsa.3240010106. Both parts
are Theorem 1 of Bloznelis, Götze, Jaworski, arXiv:0911.3013v1, for one type of vertices.
The giant strong component. Let `s` be the positive solution of `s = 1 - exp(-d s)`. The fraction
of vertices in the largest strong component converges in probability to `s²`. With probability tending
to one no two different strong components have more than `ε n` vertices each, so there is only one
component with a positive fraction of the vertices. -/
theorem giant_component {d : ℝ≥0} (hd : 1 < d) {s : ℝ} (hs : 0 < s)
    (root : s = 1 - Real.exp (-(d * s))) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (graphLaw d n).real {A | ε < |(largestComponent A : ℝ) / n - s ^ 2|})
      atTop (𝓝 0) ∧
    Tendsto (fun n => (graphLaw d n).real {A | ∃ i j, ¬ SameComponent A i j ∧
      ε * n < componentSize A i ∧ ε * n < componentSize A j}) atTop (𝓝 0) := by
  have h : 1 < (d : ℝ) := hd
  have l {n : ℕ} (A : Graph n) : largestComponent A = Agenda.largest A := by
    simp only [largestComponent, Agenda.largest, ← componentSize_eq]
  have c {n : ℕ} (A : Graph n) (i j : Fin n) : SameComponent A i j ↔ j ∈ Agenda.component A i :=
    Agenda.mem_component.symm
  simp only [graphLaw_eq, l, c, componentSize_eq]
  exact ⟨Agenda.giant_size h hs root hε, Agenda.giant_only h hε⟩

/-- **A lower bound for the fraction of zero eigenvalues.** For `d > 1` the equation `s = 1 - exp(-d s)`
has exactly one positive solution `s`. The limiting fraction `μ_d({0})` of zero eigenvalues exceeds
`1 - s²` by at least `(d²/2) exp(-3d) s³`. By `giant_component` the number `s²` is the limiting fraction
of vertices in the giant strong component. So the limiting fraction of nonzero eigenvalues is strictly
smaller than that of these vertices. The weaker bound `exp(-d)` for `μ_d({0})` is known: Coste, Zhu,
arXiv:2609.18369v1, (1.6), in Lean `SpectralEdge.Challenge.zero_atom`, PALOMAR-2026-12-18-000135. -/
theorem zero_mass_lower {d : ℝ≥0} (hd : 1 < d) {μ : ProbabilityMeasure ℂ} (hμ : IsLimitLaw d μ)
    {s : ℝ} (hs : 0 < s) (root : s = 1 - Real.exp (-(d * s))) :
    1 - s ^ 2 + (d : ℝ) ^ 2 / 2 * Real.exp (-3 * d) * s ^ 3 ≤ (μ : Measure ℂ).real {0} := by
  rw [← mass_zero hd hμ]
  exact LimitLaw.atom_lower (show 1 < (d : ℝ) from hd) hs root

/-! ### The limit of mean degree one

The library writes the critical equation for laws on `[0,∞]` without mass at the two ends. The map
`ENNReal.ofReal` and its inverse `ENNReal.toReal` pass between the two forms. -/

section Critical
open Slightly (expo mix har grow fl)

lemma expMeasure_eq : expMeasure 1 = expo := by
  rw [expo, ← withDensity_indicator measurableSet_Ioi]
  change volume.withDensity (exponentialPDF 1) = _
  refine withDensity_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with s hs
  rcases lt_or_gt_of_ne (show s ≠ 0 from hs) with h | h
  · rw [exponentialPDF_of_neg h, indicator_of_notMem (by simp [h.le])]
  · rw [exponentialPDF_of_nonneg h.le, indicator_of_mem (show s ∈ Ioi (0 : ℝ) from h)]
    simp

/-- The law of `Y` in the critical equation. -/
def realMix (ν : ProbabilityMeasure ℝ) : Measure ℝ :=
  (1 / 3 : ℝ≥0∞) • ((ν : Measure ℝ).prod ν).map (fun w => w.1 + w.2) +
    (2 / 3 : ℝ≥0∞) • ((ν : Measure ℝ).prod ν).map (fun w => w.1 / (1 + w.1 * w.2))

/-- The law of the right side of the critical equation. -/
def realStep (x : ℝ) (ν : ProbabilityMeasure ℝ) : Measure ℝ :=
  ((expMeasure 1).prod (realMix ν)).map fun w => Real.exp ((x - 1) * w.1 / 3) * w.2

lemma weights : ENNReal.ofReal (1 / 3) = 1 / 3 ∧ ENNReal.ofReal (2 / 3) = 2 / 3 := by
  constructor <;> rw [ENNReal.ofReal_div_of_pos (by norm_num)] <;> simp

variable {x : ℝ} {ν : ProbabilityMeasure ℝ}

lemma pair_pos (h : ∀ᵐ y ∂(ν : Measure ℝ), 0 < y) :
    ∀ᵐ w ∂(ν : Measure ℝ).prod (ν : Measure ℝ), 0 < w.1 ∧ 0 < w.2 :=
  (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)

instance : SFinite (realMix ν) := by
  have a := Measure.smul_finite (((ν : Measure ℝ).prod ν).map fun w : ℝ × ℝ => w.1 + w.2)
    (c := 1 / 3) (by simp)
  have b := Measure.smul_finite (((ν : Measure ℝ).prod ν).map fun w : ℝ × ℝ => w.1 / (1 + w.1 * w.2))
    (c := 2 / 3) (ENNReal.div_ne_top (by simp) (by simp))
  unfold realMix
  infer_instance

lemma realMix_pos (h : ∀ᵐ y ∂(ν : Measure ℝ), 0 < y) : ∀ᵐ y ∂realMix ν, 0 < y := by
  rw [realMix, ae_add_measure_iff]
  constructor <;> refine Measure.ae_smul_measure ?_ _ <;>
    rw [ae_map_iff (by fun_prop) measurableSet_Ioi] <;>
    filter_upwards [pair_pos h] with w hw
  · exact add_pos hw.1 hw.2
  · have := mul_pos hw.1 hw.2
    exact div_pos hw.1 (by linarith)

lemma mix_ofReal (h : ∀ᵐ y ∂(ν : Measure ℝ), 0 < y) :
    mix ((ν : Measure ℝ).map ENNReal.ofReal) = (realMix ν).map ENNReal.ofReal := by
  have o := ENNReal.measurable_ofReal
  rw [mix, realMix, Measure.map_add _ _ o, Measure.map_smul (hf := o.aemeasurable),
    Measure.map_smul (hf := o.aemeasurable), weights.1, weights.2,
    Measure.map_prod_map _ _ o o, Measure.map_map Slightly.add_meas (by fun_prop),
    Measure.map_map Slightly.har_meas (by fun_prop), Measure.map_map o (by fun_prop),
    Measure.map_map o (by fun_prop)]
  congr 2 <;> refine Measure.map_congr ?_ <;> filter_upwards [pair_pos h] with w hw
  · exact (ENNReal.ofReal_add hw.1.le hw.2.le).symm
  · have p := mul_pos hw.1 hw.2
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, har]
    rw [← ENNReal.ofReal_inv_of_pos hw.1, ← ENNReal.ofReal_add (inv_nonneg.2 hw.1.le) hw.2.le,
      ← ENNReal.ofReal_inv_of_pos (add_pos (inv_pos.2 hw.1) hw.2)]
    congr 1
    have := hw.1.ne'
    field_simp

lemma step_ofReal (h : ∀ᵐ y ∂(ν : Measure ℝ), 0 < y) :
    (expo.prod (mix ((ν : Measure ℝ).map ENNReal.ofReal))).map (fun z => grow (x - 1) z.1 * z.2) =
      (realStep x ν).map ENNReal.ofReal := by
  have o := ENNReal.measurable_ofReal
  have e : expo.prod ((realMix ν).map ENNReal.ofReal) =
      (expo.prod (realMix ν)).map (Prod.map id ENNReal.ofReal) := by
    rw [← Measure.map_prod_map _ _ measurable_id o, Measure.map_id]
  rw [mix_ofReal h, realStep, e, expMeasure_eq, Measure.map_map Slightly.step_meas (by fun_prop),
    Measure.map_map o (by fun_prop)]
  congr 1
  funext w
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, grow]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 3
  ring

/-- Two laws on `(0,∞)` agree if their images in `[0,∞]` do. -/
lemma eq_of_ofReal {m m' : Measure ℝ} (h : ∀ᵐ y ∂m, 0 < y) (h' : ∀ᵐ y ∂m', 0 < y)
    (e : m.map ENNReal.ofReal = m'.map ENNReal.ofReal) : m = m' := by
  have back {m : Measure ℝ} (h : ∀ᵐ y ∂m, 0 < y) : (m.map ENNReal.ofReal).map ENNReal.toReal = m := by
    rw [Measure.map_map ENNReal.measurable_toReal ENNReal.measurable_ofReal]
    refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
    filter_upwards [h] with y hy using ENNReal.toReal_ofReal hy.le
  rw [← back h, e, back h']

lemma realStep_pos (h : ∀ᵐ y ∂(ν : Measure ℝ), 0 < y) : ∀ᵐ y ∂realStep x ν, 0 < y := by
  rw [realStep, ae_map_iff (by fun_prop) measurableSet_Ioi]
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (realMix_pos h)] with w hw
  exact mul_pos (Real.exp_pos _) hw

lemma critical_iff : IsCriticalLaw x ν ↔
    (∀ᵐ y ∂(ν : Measure ℝ), 0 < y) ∧ Slightly.Fixed (x - 1) ((ν : Measure ℝ).map ENNReal.ofReal) := by
  have o := ENNReal.measurable_ofReal
  constructor
  · rintro ⟨p, e⟩
    refine ⟨p, (Measure.isProbabilityMeasure_map_iff o.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
    · rw [Measure.map_apply o (measurableSet_singleton 0)]
      exact measure_mono_null (fun y hy => not_lt.2 (ENNReal.ofReal_eq_zero.1 hy)) (ae_iff.1 p)
    · rw [Measure.map_apply o (measurableSet_singleton (⊤ : ℝ≥0∞))]
      simp [Set.preimage]
    · rw [step_ofReal p]
      exact congrArg _ e
  · rintro ⟨p, F⟩
    exact ⟨p, eq_of_ofReal (realStep_pos p) p ((step_ofReal p).symm.trans F.eq)⟩

/-- **The critical equation has exactly one solution** for every `x > 0`. -/
theorem critical_law_exists {x : ℝ} (hx : 0 < x) : ∃! ν, IsCriticalLaw x ν := by
  obtain ⟨a, U, -⟩ := LimitLaw.profile_law hx
  have F := (U a).2 rfl
  have := F.prob
  have t := ENNReal.measurable_toReal
  have fin : ∀ᵐ y ∂a, y ≠ 0 ∧ y ≠ (⊤ : ℝ≥0∞) :=
    .and (by simpa [ae_iff] using F.zero) (by simpa [ae_iff] using F.top)
  let ν : ProbabilityMeasure ℝ :=
    ⟨a.map ENNReal.toReal, (Measure.isProbabilityMeasure_map_iff t.aemeasurable).2 inferInstance⟩
  have p : ∀ᵐ y ∂(ν : Measure ℝ), 0 < y := by
    refine (ae_map_iff t.aemeasurable measurableSet_Ioi).2 ?_
    filter_upwards [fin] with y hy using ENNReal.toReal_pos hy.1 hy.2
  have e : (ν : Measure ℝ).map ENNReal.ofReal = a := by
    change (a.map ENNReal.toReal).map ENNReal.ofReal = a
    rw [Measure.map_map ENNReal.measurable_ofReal t]
    refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
    filter_upwards [fin] with y hy using ENNReal.ofReal_toReal hy.2
  refine ⟨ν, critical_iff.2 ⟨p, e ▸ F⟩, fun ν' h => Subtype.ext ?_⟩
  obtain ⟨p', F'⟩ := critical_iff.1 h
  exact eq_of_ofReal p' p (((U _).1 F').trans e.symm)

lemma profile_eq (hx : 0 < x) (h : IsCriticalLaw x ν) :
    Slightly.G x = 4 * ∫ w, w.1 * w.2 / (1 + w.1 * w.2) ∂(ν : Measure ℝ).prod ν := by
  obtain ⟨a, U, e⟩ := LimitLaw.profile_law hx
  obtain ⟨p, F⟩ := critical_iff.1 h
  have o := ENNReal.measurable_ofReal
  rw [e, ← (U _).1 F, Measure.map_prod_map _ _ o o,
    integral_map (by fun_prop) Slightly.fl_meas.aestronglyMeasurable]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [pair_pos p] with w hw
  simp only [Prod.map_fst, Prod.map_snd, fl, Slightly.flow, ENNReal.toReal_ofReal hw.1.le,
    ENNReal.toReal_ofReal hw.2.le]

end Critical

lemma tendsto_degree : Tendsto (fun d : ℝ≥0 => (d : ℝ)) (𝓝[>] 1) (𝓝[>] 1) :=
  tendsto_nhdsWithin_iff.2 ⟨(NNReal.continuous_coe.tendsto' 1 1 rfl).mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun d (h : 1 < d) => show (1 : ℝ) < d from h⟩

/-- **The critical profile**, with its equation, the convergence of all derivatives, and its shape. -/
theorem critical_profile {μ : ℝ≥0 → ProbabilityMeasure ℂ} (hμ : ∀ d, 1 < d → IsLimitLaw d (μ d)) :
    ∃ G : ℝ → ℝ,
      (∀ x > 0, ∀ ν, IsCriticalLaw x ν →
        G x = 4 * ∫ w, w.1 * w.2 / (1 + w.1 * w.2) ∂(ν : Measure ℝ).prod ν) ∧
      (∀ (j : ℕ) (K : Set ℝ), IsCompact K → K ⊆ Ici 0 →
        TendstoUniformlyOn (fun (d : ℝ≥0) => iteratedDerivWithin j (ringMass d (μ d)) (Ici 0))
          (iteratedDerivWithin j G (Ici 0)) (𝓝[>] 1) K) ∧
      ContDiffOn ℝ ∞ G (Ici 0) ∧ StrictMonoOn G (Ici 0) ∧ G 0 = 0 ∧ Tendsto G atTop (𝓝 2) ∧
      (fun x => G x - (x + 3 / 2 * x ^ 2 - 15 / 2 * x ^ 3)) =O[𝓝[>] 0] fun x => x ^ 4 := by
  obtain ⟨g0, gm, g2, gs, -⟩ := LimitLaw.profile_shape
  refine ⟨Slightly.G, fun x hx ν h => profile_eq hx h, fun j K hK hk => ?_, gs, gm, g0, g2,
    LimitLaw.critical_expansion⟩
  intro u hu
  filter_upwards [tendsto_degree.eventually (LimitLaw.critical_uniform hK hk j u hu),
    self_mem_nhdsWithin] with d h (hd : 1 < d) x hx
  have e : ringMass d (μ d) = fun y => Slightly.radialWindow LimitLaw.law ((d : ℝ), y) := by
    funext y
    have ne : (d : ℝ) ≠ 1 := (show (1 : ℝ) < d from hd).ne'
    simp only [ringMass, Slightly.radialWindow, ne, ite_false, Real.toNNReal_coe, radial_law hd (hμ d hd)]
  rw [e]
  exact h x hx

/-- **The limiting fraction of nonzero eigenvalues near degree one** is asymptotic to `2 (d - 1)²`. -/
theorem nonzero_mass_critical {μ : ℝ≥0 → ProbabilityMeasure ℂ}
    (hμ : ∀ d, 1 < d → IsLimitLaw d (μ d)) :
    Tendsto (fun d : ℝ≥0 => (1 - (μ d : Measure ℂ).real {0}) / ((d : ℝ) - 1) ^ 2) (𝓝[>] 1) (𝓝 2) := by
  have s : Tendsto (fun d : ℝ≥0 => (d : ℝ) - 1) (𝓝[>] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      simpa using (tendsto_nhdsWithin_iff.1 tendsto_degree).1.sub_const 1,
      eventually_mem_nhdsWithin.mono fun d (h : 1 < d) => sub_pos.2 (show (1 : ℝ) < d from h)⟩
  refine ((Slightly.nonzero_mass (μ := LimitLaw.law) fun _ => LimitLaw.weak).comp s).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 1 < d)
  simp only [Function.comp_apply, Slightly.off, add_sub_cancel, Real.toNNReal_coe, mass_zero hd (hμ d hd)]
  ring

end SparseLaw.LimitingLaw
