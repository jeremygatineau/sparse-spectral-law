module

public import SparseLaw.Slope.ConditionalJetRead

@[expose] public section


/-! # Exact radial identity on the common label space -/
open MeasureTheory ProbabilityTheory Set Filter Finset Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner.Trial
open Stationary Stationary.Tree PoissonLaw Slightly Slightly.ConditionalJet Parameters
variable {d : ℝ≥0} {D : ℝ} {T : Trial d D}
  {Y : Ω → ℝ} (R : T.Realization Y)

def pack (Y : Ω → ℝ) (z : Ω) : Label × Lists :=
  (z 0,list Y (readAt (sideIndex true) (split z).2),
    list Y (readAt (sideIndex false) (split z).2))

include R in
lemma packing : MeasurePreserving (pack Y) T.params.env (T.params.law.prod T.lists) := by
  let P := T.params
  have l : Measurable (list Y) :=
    measurable_pi_iff.mpr fun i => R.law.measurable.comp (measurable_readAt _)
  let V (b : Bool) := list Y ∘ readAt (sideIndex b)
  have h (b) : MeasurePreserving (V b) P.env (iidLaw T.Z) := by
    have k : MeasurePreserving (list Y) P.env (iidLaw T.Z) := by
      refine ⟨l,?_⟩
      have a := map_blocks P.law childIndex_injective R.law.measurable
      exact a.trans (by rw [show envMeasure P.law = T.params.env from rfl,R.law.map_eq]; rfl)
    exact k.comp (readAt_preserving P.law (sideIndex_injective b))
  have i : IndepFun (V true) (V false) P.env := (indep_sides P.law true).comp l l
  have r : MeasurePreserving (fun z => (V true z,V false z)) P.env T.lists := by
    refine ⟨(h true).measurable.prodMk (h false).measurable,?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map (h true).aemeasurable
      (h false).aemeasurable).mp i,(h true).map_eq,(h false).map_eq]
    rfl
  exact ((MeasurePreserving.id P.law).prod r).comp (root P.law)

def packed (t : ℝ) (z : Label × Lists) := listFlux t (z.1.1,z.1.2.1) z.2
lemma packed_meas (t : ℝ) : Measurable (packed t) := by
  apply measurable_from_prod_countable_right
  intro l
  unfold packed listFlux flux
  dsimp only
  fun_prop

lemma observe_meas {t : ℝ} (m : Measurable Y) : Measurable (observe Y t) := by
  have a := sum_meas true m
  have b := sum_meas false m
  unfold observe flux
  fun_prop

include R in
lemma observe_int : Integrable (observe Y T.tilt) T.params.env := by
  refine Integrable.of_bound (observe_meas R.law.measurable).aestronglyMeasurable 1 ?_
  filter_upwards [T.params.sums_nn R.nn] with z h
  have a : 0 ≤ sumAt true Y z := h true _
  have b : 0 ≤ sumAt false Y z := h false _
  have t := T.tilt_bound.1
  unfold observe flux
  rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity),one_mul]
  exact le_add_of_nonneg_left zero_le_one

include R in
theorem residual_read :
    1 - LogInsert.Segment.meanRead d (law T.hd T.q) T.q =
      T.params.mass * ∫ z, observe Y T.tilt z ∂T.params.env := by
  have m := packing R
  have h : Integrable (packed T.tilt) (T.params.law.prod T.lists) := by
    rw [← m.map_eq,integrable_map_measure (packed_meas _).aestronglyMeasurable m.aemeasurable]
    exact observe_int R
  have e : (∫ z, observe Y T.tilt z ∂T.params.env) =
      ∫ l, T.value (l.1,l.2.1) ∂T.params.law := by
    change (∫ z, packed T.tilt (pack Y z) ∂T.params.env) = _
    rw [← integral_map m.aemeasurable (packed_meas _).aestronglyMeasurable,
      m.map_eq,integral_prod _ h]
    rfl
  rw [e]
  have i : Integrable (fun l : Label => T.value (l.1,l.2.1)) T.params.law :=
    h.integral_prod_left
  have v := hasSum_integral_measure (μ := fun z : Index =>
    ENNReal.ofReal (T.params.prob z) • Measure.dirac (label z)) i
  have b := T.accepted.mul T.params.length_sum
    (T.accepted.summable.norm.mul_norm T.params.length_sum.summable.norm).of_norm
  rw [mul_one] at b
  refine b.unique ((v.mul_left T.params.mass).congr_fun ?_)
  intro z
  rw [integral_smul_measure,integral_dirac,smul_eq_mul,ENNReal.toReal_ofReal (T.params.nn z)]
  simp only [prob,label]
  ring

end SparseLaw.Slope.Survival.Corner.Trial
