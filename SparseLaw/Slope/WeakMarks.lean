module

public import SparseLaw.Slope.ReplaceInput
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section


/-! # Uniform log tests on a weak neighbourhood

A compact set of marks carries all but a small mass simultaneously
along a converging sequence. Arzelà–Ascoli then makes weak convergence
uniform on the bounded Lipschitz unit ball. Add the common zero atom
only after applying this estimate on the log axis.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert
open PoissonLaw Survival

private lemma vary {ν : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (L : Tendsto ν atTop (𝓝 μ)) {f : ℕ → C(ℝ,ℝ)} {g : C(ℝ,ℝ)}
    (nf : ∀ n, f n ∈ C1.family) (ng : g ∈ C1.family) (U : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n => ∫ x, f n x ∂(ν n : Measure ℝ)) atTop (𝓝 (∫ x, g x ∂(μ : Measure ℝ))) := by
  let G : Test := C1.bounded _ g.continuous 1 ng.2
  have A : Tendsto (fun n => ∫ x, g x ∂(ν n : Measure ℝ)) atTop (𝓝 (∫ x, g x ∂(μ : Measure ℝ))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp L G
  have tight := isTightMeasureSet_of_isCompact_closure (S := insert μ (range ν))
    (by rw [L.isCompact_insert_range.isClosed.closure_eq]; exact L.isCompact_insert_range)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have d : 0 < ε/5 := by positivity
  obtain ⟨K,hK,T⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp tight
    _ (ENNReal.ofReal_pos.mpr d)
  have V := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp U K hK
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp V _ d,Metric.tendsto_nhds.mp A _ d] with n h j
  have a : (ν n : Measure ℝ).real Kᶜ ≤ ε/5 :=
    ENNReal.toReal_le_of_le_ofReal d.le (T _ ⟨ν n,.inr (mem_range_self n),rfl⟩)
  have I : Integrable (f n) (ν n : Measure ℝ) :=
    .of_bound (f n).continuous.aestronglyMeasurable 1 (.of_forall (nf n).2)
  have J : Integrable g (ν n : Measure ℝ) :=
    .of_bound g.continuous.aestronglyMeasurable 1 (.of_forall ng.2)
  let F := fun x => f n x - g x
  have bound : ‖∫ x, F x ∂(ν n : Measure ℝ)‖ ≤ ε/5+2*(ε/5) := by
    have c := (integrable_const (μ := (ν n : Measure ℝ)) (2:ℝ)).indicator hK.measurableSet.compl
    have i : Integrable (fun x => ε/5+Kᶜ.indicator (fun _ => (2:ℝ)) x) (ν n : Measure ℝ) :=
      (integrable_const _).add c
    refine (norm_integral_le_of_norm_le i (.of_forall fun x => ?_)).trans ?_
    · by_cases xK : x ∈ K
      · rw [indicator_of_notMem (notMem_compl_iff.mpr xK),add_zero]
        simpa [F,dist_eq_norm, norm_sub_rev] using (h x xK).le
      rw [indicator_of_mem (mem_compl xK)]
      exact (norm_sub_le _ _).trans (by linarith [(nf n).2 x,ng.2 x])
    · rw [integral_add (integrable_const _) c,integral_const,probReal_univ,one_smul,
        integral_indicator_const _ hK.measurableSet.compl,smul_eq_mul]
      linarith
  unfold F at bound
  rw [integral_sub I J,← dist_eq_norm] at bound
  exact (dist_triangle _ _ _).trans_lt ((add_le_add bound j.le).trans_lt (by linarith))

theorem weak_tests (μ : ProbabilityMeasure ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ ν : ProbabilityMeasure ℝ in 𝓝 μ, ∀ f ∈ C1.family,
      |(∫ x, f x ∂(ν : Measure ℝ)) - ∫ x, f x ∂(μ : Measure ℝ)| ≤ ε := by
  by_contra! bad
  let S := {ν : ProbabilityMeasure ℝ | ∃ f ∈ C1.family, ε < |(∫ x, f x ∂(ν : Measure ℝ)) - ∫ x, f x ∂(μ : Measure ℝ)|}
  obtain ⟨ν,H,L⟩ := mem_closure_iff_seq_limit.mp (show μ ∈ closure S from mem_closure_iff_frequently.mpr bad)
  change ∀ n, ∃ f ∈ C1.family, ε < |(∫ x, f x ∂(ν n : Measure ℝ)) - ∫ x, f x ∂(μ : Measure ℝ)| at H
  choose f nf fail using H
  obtain ⟨g,ng,φ,hφ,U⟩ := C1.compact.tendsto_subseq nf
  have A := vary (L.comp hφ.tendsto_atTop) (fun n => nf (φ n)) ng U
  have B := vary (ν := fun _ => μ) tendsto_const_nhds (fun n => nf (φ n)) ng U
  have C := A.sub B
  rw [sub_self] at C
  obtain ⟨n,h⟩ := (C.eventually (Metric.ball_mem_nhds _ he)).exists
  rw [Real.dist_eq,sub_zero] at h
  exact (fail (φ n)).not_ge h.le

local notation "E" => ENNReal.ofReal
variable {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1)

def logLaw (z : RealLaw) : ProbabilityMeasure ℝ :=
  ⟨z.law.map log,(Measure.isProbabilityMeasure_map_iff measurable_log.aemeasurable).mpr z.prob⟩

def positive (μ : ProbabilityMeasure ℝ) : RealLaw :=
  ⟨(μ : Measure ℝ).map exp,(Measure.isProbabilityMeasure_map_iff measurable_exp.aemeasurable).mpr
    inferInstance⟩

def full (hs : s ∈ Ioc (0:ℝ) 1) (μ : ProbabilityMeasure ℝ) : RealLaw :=
  ⟨E (1-s) • Measure.dirac 0 + E s • (positive μ).law,by
    constructor
    rw [add_apply,smul_apply,smul_apply,measure_univ,measure_univ,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one,← ENNReal.ofReal_add (sub_nonneg.mpr hs.2) hs.1.le,
      sub_add_cancel, ENNReal.ofReal_one]⟩

lemma full_nn (μ : ProbabilityMeasure ℝ) : ∀ᵐ y ∂(full hs μ).law, 0 ≤ y := by
  refine ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure (by simp) _,Measure.ae_smul_measure ?_ _⟩
  exact (ae_map_iff measurable_exp.aemeasurable measurableSet_Ici).mpr
    (.of_forall fun x => (exp_pos x).le)

lemma full_eq {a z : RealLaw} (h : Split s a z) : (full hs (logLaw z)).law = a.law := by
  have p : (positive (logLaw z)).law = z.law := by
    change (z.law.map log).map exp = _
    rw [Measure.map_map measurable_exp measurable_log]
    exact (Measure.map_congr (g := id) (h.active.mono fun _ hy => exp_log hy)).trans Measure.map_id
  rw [h.law,← p]
  rfl

lemma expectation (μ : ProbabilityMeasure ℝ) {K : ℝ} {f : ℝ → ℝ} (m : Measurable f)
    (b : ∀ x ≥ 0, |f x| ≤ K) :
    (∫ x, f x ∂(full hs μ).law) = (1-s)*f 0 + s*∫ x, f (exp x) ∂(μ : Measure ℝ) := by
  have i : Integrable f (Measure.dirac (0:ℝ)) := integrable_dirac (by simp)
  have j : Integrable f ((μ : Measure ℝ).map exp) :=
    .of_bound m.aestronglyMeasurable K ((ae_map_iff measurable_exp.aemeasurable
      (measurableSet_le m.norm measurable_const)).mpr (.of_forall fun x => b _ (exp_pos x).le))
  unfold full positive
  dsimp
  rw [integral_add_measure (i.smul_measure ENNReal.ofReal_ne_top)
    (j.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hs.2), ENNReal.toReal_ofReal hs.1.le,
    integral_dirac,smul_eq_mul,smul_eq_mul,integral_map measurable_exp.aemeasurable
      m.aestronglyMeasurable]

theorem weak_close (μ : ProbabilityMeasure ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ ν : ProbabilityMeasure ℝ in 𝓝 μ, Close (full hs ν).law (full hs μ).law ε := by
  filter_upwards [weak_tests μ he] with ν H
  intro K k f m b l
  rw [expectation hs ν m b,expectation hs μ m b,add_sub_add_left_eq_sub,← mul_sub,
    abs_mul,abs_of_pos hs.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans ?_
  rcases k.eq_or_lt with rfl|p
  · have z (x : ℝ) := abs_nonpos_iff.mp (b _ (exp_pos x).le)
    simp [z]
  let G := fun x => f (exp x)/K
  have j : LipschitzWith 1 G := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
    simp only [G,Real.dist_eq, NNReal.coe_one,one_mul,← sub_div,abs_div,abs_of_pos p]
    rw [div_le_iff₀ p,mul_comm]
    exact l _ (abs_nonneg _) _ _ (Rel.exp_pair le_rfl)
  have h := H ⟨G,j.continuous⟩ ⟨j,fun x => by
    change |f (exp x)/K| ≤ 1
    rw [abs_div,abs_of_pos p,div_le_iff₀ p,one_mul]
    exact b _ (exp_pos _).le⟩
  simp only [ContinuousMap.coe_mk,G,integral_div,← sub_div,abs_div,abs_of_pos p] at h
  rw [mul_comm]
  exact (div_le_iff₀ p).mp h

end SparseLaw.Slope.LogInsert
