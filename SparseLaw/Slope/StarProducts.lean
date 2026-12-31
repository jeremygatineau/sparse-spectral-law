module

public import SparseLaw.Slope.SharedFlags
public import SparseLaw.Slope.StarsMean

@[expose] public section


/-! # Three independent cuts on the prescribed Poisson star

Restrict to two outgoing and one incoming edge. The three readings
then have their ordinary independent laws, with the two Poisson
probabilities multiplying the measure.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.StarBound
open Stationary Stationary.Tree Flow Shared

abbrev Triple (X : Type) := (X × X) × X
def three {X : Type} [MeasurableSpace X] (μ : Measure X) := (μ.prod μ).prod μ
def showCounts : Set Star := (({2} : Set ℕ) ×ˢ univ) ×ˢ (({1} : Set ℕ) ×ˢ univ)
lemma counts_meas : MeasurableSet showCounts :=
  ((measurableSet_singleton _).prod MeasurableSet.univ).prod
    ((measurableSet_singleton _).prod MeasurableSet.univ)

def read {X : Type} (f : Env → X) (w : Star) : Triple X :=
  ((f (w.1.2 0),f (w.1.2 1)),f (w.2.2 0))

lemma mread {X : Type} [MeasurableSpace X] {f : Env → X} (m : Measurable f) :
    Measurable (read f) := by unfold read; fun_prop

def weight (d : ℝ≥0) := poissonMeasure d {2} * poissonMeasure d {1}

lemma readings {X : Type} [MeasurableSpace X] {f : Env → X} (m : Measurable f) (d : ℝ≥0) :
    ((roots d).restrict showCounts).map (read f) = weight d • three ((poisson d).map f) := by
  let s := fun n : ℕ => ({n} : Set ℕ) ×ˢ (univ : Set (ℕ → Env))
  have a {Y : Type} [MeasurableSpace Y] (n : ℕ) {g : (ℕ → Env) → Y} (mg : Measurable g) :
      ((sides d).restrict (s n)).map (g ∘ Prod.snd) = poissonMeasure d {n} • (lists d).map g := by
    unfold s sides
    rw [← Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_singleton,
      Measure.prod_smul_left,Measure.dirac_prod,Measure.map_smul _ (mg.comp measurable_snd).aemeasurable,
      Measure.map_map (mg.comp measurable_snd) (by fun_prop)]
    rfl
  let g := fun w : ℕ → Env => (f (w 0),f (w 1))
  let h := fun w : ℕ → Env => f (w 0)
  have mg : Measurable g := by unfold g; fun_prop
  have mh : Measurable h := by unfold h; fun_prop
  have E : (lists d).map g = ((poisson d).map f).prod ((poisson d).map f) := by
    have l : MeasurePreserving (fun w : ℕ → Env => (w 0,w 1)) (lists d) (edges d) := list_pair d
    exact (Measure.map_map (m.prodMap m) l.measurable).symm.trans
      ((congrArg (fun ν => ν.map (Prod.map f f)) l.map_eq).trans
        (Measure.map_prod_map _ _ m m).symm)
  have J : (lists d).map h = (poisson d).map f := by
    have e : (lists d).map (fun w => w 0) = poisson d := infinitePi_eval _ 0
    exact (Measure.map_map m (measurable_pi_apply 0)).symm.trans (congrArg (Measure.map f) e)
  change (((sides d).prod (sides d)).restrict (s 2 ×ˢ s 1)).map
    (Prod.map (g ∘ Prod.snd) (h ∘ Prod.snd)) = _
  rw [← Measure.prod_restrict,← Measure.map_prod_map _ _ (mg.comp measurable_snd)
    (mh.comp measurable_snd),a 2 mg,a 1 mh,E,J,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
  rfl

end SparseLaw.Slope.Survival.StarBound
