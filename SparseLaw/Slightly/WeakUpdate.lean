module

public import SparseLaw.Slightly.Weak
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section


/-! # Passing a shared update through a weak limit

Only continuity at almost every pair under the limiting product law
is used. At a continuity point, the closure of the inverse image of
a closed set adds no point.
-/
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly

abbrev MarkPair := ℝ≥0∞ × ℝ≥0∞

lemma shared_update {π : ℕ → ProbabilityMeasure MarkPair} {ρ : ProbabilityMeasure MarkPair}
    (L : Tendsto π atTop (𝓝 ρ))
    {f : MarkPair × MarkPair → MarkPair} (m : Measurable f)
    (c : ∀ᵐ z ∂(ρ : Measure MarkPair).prod (ρ : Measure MarkPair), ContinuousAt f z)
    {F : MarkPair → ℝ} (h : Continuous F) :
    Tendsto (fun n => ∫ z, F (f z) ∂(π n : Measure MarkPair).prod (π n : Measure MarkPair))
      atTop (𝓝 (∫ z, F (f z) ∂(ρ : Measure MarkPair).prod (ρ : Measure MarkPair))) := by
  let P := fun σ : ProbabilityMeasure MarkPair => σ.prod σ
  have V : Tendsto (fun n => P (π n)) atTop (𝓝 (P ρ)) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp (L.prodMk_nhds L)
  have A : Tendsto (fun n => (P (π n)).map f) atTop (𝓝 ((P ρ).map f)) := by
    refine tendsto_of_forall_isClosed_limsup_le' fun K k => ?_
    let S := f ⁻¹' K
    have E : closure S =ᵐ[(P ρ : Measure (MarkPair × MarkPair))] S := by
      filter_upwards [c] with z u
      refine ⟨fun j => ?_,fun j => subset_closure (s := S) j⟩
      obtain ⟨w,W,B⟩ := mem_closure_iff_seq_limit.mp j
      exact k.mem_of_tendsto (u.tendsto.comp B) (.of_forall W)
    simp only [ProbabilityMeasure.toMeasure_map,Measure.map_apply m k.measurableSet]
    rw [← measure_congr E]
    exact (limsup_le_limsup (.of_forall fun _ => measure_mono subset_closure)).trans
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto V isClosed_closure)
  have U := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp A
    (BoundedContinuousFunction.mkOfCompact ⟨F,h⟩)
  have e (σ : ProbabilityMeasure MarkPair) :
      (∫ z, F z ∂((P σ).map f : Measure MarkPair)) =
      ∫ z, F (f z) ∂(σ : Measure MarkPair).prod (σ : Measure MarkPair) :=
    integral_map m.aemeasurable h.aestronglyMeasurable
  rw [← e]
  exact U.congr fun _ => e _

end SparseLaw.Slightly
