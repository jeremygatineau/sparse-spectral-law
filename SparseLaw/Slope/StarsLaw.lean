module

public import SparseLaw.Slope.Stars

@[expose] public section


/-! # The laws of the two stars and the mass of their common event -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal
noncomputable section
namespace SparseLaw.Slope.Stars
open Flow Stationary.Tree

private lemma first_preserving (d : ℝ≥0) :
    MeasurePreserving (fun z : ℕ → Env => z 0) (lists d) (poisson d) :=
  ⟨measurable_pi_apply 0, infinitePi_eval _ 0⟩

lemma child_preserving (d : ℝ≥0) : MeasurePreserving child (poisson d) (poisson d) :=
  (first_preserving d).comp (measurePreserving_snd.comp
    (measurePreserving_snd.comp (unpack_preserving d)))

lemma skipIn_preserving (d : ℝ≥0) : MeasurePreserving skipIn (roots d) (roots d) := by
  have P : MeasurePreserving (fun z : ℕ → Env => fun i => child (z i)) (lists d) (lists d) := by
    have m := (child_preserving d).measurable
    refine ⟨measurable_pi_iff.mpr fun i => m.comp (measurable_pi_apply i), ?_⟩
    exact (Measure.infinitePi_map_pi (fun _ : ℕ => poisson d) (fun _ => m)).trans
      (by simp only [(child_preserving d).map_eq]; rfl)
  exact (MeasurePreserving.id (sides d)).prod ((MeasurePreserving.id (poissonMeasure d)).prod P)

end SparseLaw.Slope.Stars
