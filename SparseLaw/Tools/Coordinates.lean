module

public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section


/-! # Coordinates of an infinite product measure

A coordinate of an infinite product has its own factor as law (`infinitePi_eval`), the coordinates of a
random family with a product law are independent (`indep_coordinates_of_map`), and an iid family read along
an injection is again iid (`infinitePi_map_reindex`). -/
open MeasureTheory ProbabilityTheory
namespace SparseLaw
variable {ι α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
  (ν : ι → Measure α) [∀ i, IsProbabilityMeasure (ν i)]

omit [MeasurableSpace α] ν in
/-- A coordinate of an infinite product has its own factor as law. -/
theorem infinitePi_eval {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (ν : (i : ι) → Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)] (i : ι) :
    (Measure.infinitePi ν).map (fun z => z i) = ν i :=
  Measure.infinitePi_map_eval ν i

/-- The coordinates of a family with a product law are independent. -/
theorem indep_coordinates_of_map {μ : Measure Ω} {Z : Ω → ι → α}
    (hm : Measurable Z) (he : μ.map Z = Measure.infinitePi ν) :
    iIndepFun (fun i ω => Z ω i) μ := by
  have m (i) : Measurable fun ω => Z ω i := (measurable_pi_apply i).comp hm
  have e (i) : μ.map (fun ω => Z ω i) = ν i := by
    rw [← infinitePi_eval ν i, ← he, Measure.map_map (measurable_pi_apply i) hm]; rfl
  have : IsProbabilityMeasure μ := by
    have : IsProbabilityMeasure (μ.map Z) := he ▸ inferInstance
    exact Measure.isProbabilityMeasure_of_map hm.aemeasurable
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map m]
  simpa only [e] using he

omit [MeasurableSpace Ω] ν in
/-- An iid product read along an injection is again the iid product. -/
theorem infinitePi_map_reindex {κ : Type*} (ν : Measure α) [IsProbabilityMeasure ν]
    {f : κ → ι} (hf : Function.Injective f) :
    (Measure.infinitePi fun _ : ι => ν).map (fun w k => w (f k)) =
      Measure.infinitePi fun _ : κ => ν := by
  have ind := (indep_coordinates_of_map (fun _ : ι => ν) measurable_id Measure.map_id).precomp hf
  have h := (iIndepFun_iff_map_fun_eq_infinitePi_map fun k => measurable_pi_apply (f k)).1 ind
  simpa only [id, infinitePi_eval] using h

end SparseLaw
