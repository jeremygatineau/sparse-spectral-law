module

public import SparseLaw.Slope.CubicRobust

@[expose] public section


/-! # The actual critical pairs in the perturbation estimate -/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
open PoissonLaw Survival

lemma weak_positive (μ : RealLaw) (p : ∀ᵐ x ∂μ.law, 0 < x) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ y in 𝓝 (logLaw μ), ∀ ν : RealLaw, (∀ᵐ x ∂ν.law, 0 < x) →
      logLaw ν = y → Close ν.law μ.law ε := by
  have s : (1:ℝ) ∈ Ioc 0 1 := ⟨one_pos,le_rfl⟩
  have a (m : RealLaw) (h : ∀ᵐ x ∂m.law, 0 < x) : (full s (logLaw m)).law = m.law :=
    full_eq s (show Split 1 m m from ⟨one_pos,le_rfl,h,by simp⟩)
  filter_upwards [weak_close s (logLaw μ) e] with y h ν q eq
  rwa [← eq,a ν q,a μ p] at h

namespace Cubic
open Slightly
def mark (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] : RealLaw :=
  ⟨ν.map ENNReal.toReal,(Measure.isProbabilityMeasure_map_iff
    ENNReal.measurable_toReal.aemeasurable).mpr inferInstance⟩

def lengthLaw (a : ℝ) : RealLaw :=
  ⟨expo.map (fun s => exp (a/3*s)),(Measure.isProbabilityMeasure_map_iff
    (by fun_prop : Measurable fun s => exp (a/3*s)).aemeasurable).mpr inferInstance⟩

variable {a : ℝ} {ν : Measure ℝ≥0∞} [IsProbabilityMeasure ν]

lemma mark_pos (F : Fixed a ν) : ∀ᵐ x ∂(mark ν).law, 0 < x :=
  (ae_map_iff ENNReal.measurable_toReal.aemeasurable measurableSet_Ioi).mpr
    (F.tame.ne.mono fun _ h => ENNReal.toReal_pos h.1 h.2)

lemma length_pos (a : ℝ) : ∀ᵐ x ∂(lengthLaw a).law, 0 < x :=
  (ae_map_iff (by fun_prop : Measurable fun s => exp (a/3*s)).aemeasurable
    measurableSet_Ioi).mpr (.of_forall fun _ => exp_pos _)

lemma length_cont : Continuous (fun a => logLaw (lengthLaw a)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have e (b : ℝ) : (∫ y, f y ∂(logLaw (lengthLaw b) : Measure ℝ)) =
      ∫ s, f (b/3*s) ∂expo := by
    change (∫ y, f y ∂((expo.map (fun s => exp (b/3*s))).map log)) = _
    rw [Measure.map_map measurable_log (by fun_prop),integral_map
      (measurable_log.comp (by fun_prop)).aemeasurable f.continuous.aestronglyMeasurable]
    simp
  simp only [e]
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
    (.of_forall fun b => by fun_prop) (.of_forall fun _ => .of_forall fun _ => f.norm_coe_le_norm _)
    (integrable_const _)
    (.of_forall fun s => (show Continuous (fun b : ℝ => f (b/3*s)) by fun_prop).continuousAt.tendsto)

lemma exact_pairs (a : ℝ) (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] :
    (data a ν).Approx (mark ν) (lengthLaw a) 0 := by
  refine ⟨(ae_map_iff ENNReal.measurable_toReal.aemeasurable measurableSet_Ici).mpr
    (.of_forall fun _ => ENNReal.toReal_nonneg), (length_pos a).mono fun _ h => h.le,?_⟩
  intro K _ f m b
  have l : Integrable (f ∘ left a) (ν.prod expo) :=
    .of_bound (m.comp (ml a)).aestronglyMeasurable K
      (.of_forall fun z => b (left a z) ENNReal.toReal_nonneg le_rfl)
  have r : Integrable (f ∘ right a) (ν.prod expo) :=
    .of_bound (m.comp (mr a)).aestronglyMeasurable K
      (.of_forall fun z => b (right a z) le_rfl ENNReal.toReal_nonneg)
  have c := (integrable_map_measure m.aestronglyMeasurable (ml a).aemeasurable).mpr l
  have d := (integrable_map_measure m.aestronglyMeasurable (mr a).aemeasurable).mpr r
  have w : Measurable (fun s => exp (a/3*s)) := by fun_prop
  have h : (mark ν).law.prod (lengthLaw a).law =
      (ν.prod expo).map (Prod.map ENNReal.toReal (fun s => exp (a/3*s))) :=
    Measure.map_prod_map ν expo ENNReal.measurable_toReal w
  change |(∫ z, f z ∂(ENNReal.ofReal (2/3) • pair a ν)) - _| ≤ _
  rw [mul_zero,abs_nonpos_iff,sub_eq_zero,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal (by norm_num),pair,integral_add_measure c d,
    integral_map (ml a).aemeasurable m.aestronglyMeasurable,
    integral_map (mr a).aemeasurable m.aestronglyMeasurable,Skipped.twoCases,h]
  have j (i : Bool) : Measurable (fun z => f (Skipped.triple i z)) :=
    m.comp (Skipped.triple_meas i)
  rw [integral_map (ENNReal.measurable_toReal.prodMap w).aemeasurable
      (j true).aestronglyMeasurable,
    integral_map (ENNReal.measurable_toReal.prodMap w).aemeasurable
      (j false).aestronglyMeasurable]
  rfl

end Cubic
end SparseLaw.Slope.LogInsert
