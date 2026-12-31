module

public import SparseLaw.Slope.SharedLength
public import SparseLaw.Slope.WindowLogs

@[expose] public section


/-! # Finite vectors at a common positive width on one tree

The two vector inputs read independent side blocks. Every linear
projection is a scalar input, with floor equal to the same projection
of the vector of widths. This includes signed projections.
-/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Shared
open PoissonLaw Stationary Stationary.Tree Slightly

variable {I : Type} [Fintype I]

def prices (q : I → Price) : Marks I := fun i => q i

def messageAt (d : ℝ≥0) (q : I → Price) (v : ℝ) (w : Env) : Marks I :=
  fun i => stationary d (q i) v w

def inputAtSide (d : ℝ≥0) (q : I → Price) (v : ℝ) (b : Bool) (w : Env) : Marks I :=
  fun i => branchInput offspring d v b (stationary d (q i) v) w

def joint (d : ℝ≥0) (q : I → Price) (v : ℝ) :=
  (toP (poisson d)).map (messageAt d q v)
def input (d : ℝ≥0) (q : I → Price) (v : ℝ) :=
  (toP (poisson d)).map (inputAtSide d q v true)

variable {d : ℝ≥0} (q : I → Price) (hd : 0 < (d:ℝ)) {v : ℝ} (h : 0 < v)
include hd h

omit [Fintype I] in
lemma message_meas : Measurable (messageAt d q v) :=
  measurable_pi_iff.mpr fun i => (stationary_spec hd (q i).2.1 h).1

omit [Fintype I] in
lemma input_meas (b : Bool) : Measurable (inputAtSide d q v b) :=
  measurable_pi_iff.mpr fun i => measurable_branchInput d v (stationary_spec hd (q i).2.1 h).1 b

omit [Fintype I] in
lemma input_pair :
    (poisson d).map (fun w => (inputAtSide d q v false w,inputAtSide d q v true w)) =
      (input d q v : Measure (Marks I)).prod (input d q v : Measure (Marks I)) := by
  let f := fun w i => inputAt d v (stationary d (q i) v) w
  have mf : Measurable f := measurable_pi_iff.mpr fun i =>
    measurable_inputAt d v (stationary_spec hd (q i).2.1 h).1
  have e (b : Bool) : inputAtSide d q v b = f ∘ readAt (sideIndex b) := by
    ext w i
    exact congrFun (branchInput_eq d v b (stationary d (q i) v)) w
  have D : IndepFun (inputAtSide d q v false) (inputAtSide d q v true) (poisson d) := by
    rw [e,e]
    exact (indep_sides _ false).comp mf mf
  have J (b) : (poisson d).map (inputAtSide d q v b) = (poisson d).map f := by
    rw [e,← Measure.map_map mf (measurable_readAt _),
      show (poisson d).map _ = poisson d from (readAt_preserving _ (sideIndex_injective b)).map_eq]
  rw [(indepFun_iff_map_prod_eq_prod_map_map (input_meas q hd h false).aemeasurable
    (input_meas q hd h true).aemeasurable).mp D,J false,← J true]
  rfl

lemma projection (L : StrongDual ℝ (Marks I)) :
    (input d q v : Measure (Marks I)).map L =
      (mixture d (L (fun _ => v)) (project (joint d q v) L)).law := by
  have e : L ∘ inputAtSide d q v true =
      branchInput offspring d (L (fun _ => v)) true (L ∘ messageAt d q v) := by
    ext w
    have R : inputAtSide d q v true w = (fun _ => v) +
        (d:ℝ)⁻¹ • ∑ j, messageAt d q v (offspring.child w true j) := by
      ext i
      simp [inputAtSide,messageAt,branchInput,LogRatio.Tree.avg,Finset.sum_apply,div_eq_inv_mul]
    rw [Function.comp_apply,R,map_add,map_smul,map_sum]
    simp [branchInput,LogRatio.Tree.avg,div_eq_inv_mul]
  have j : (project (joint d q v) L).law = (poisson d).map (L ∘ messageAt d q v) :=
    Measure.map_map L.continuous.measurable (message_meas q hd h)
  change ((poisson d).map (inputAtSide d q v true)).map L = _
  rw [Measure.map_map L.continuous.measurable (input_meas q hd h true),e,
    input_law _ (L.continuous.measurable.comp (message_meas q hd h))]
  have m : Measurable (L ∘ messageAt d q v) := L.continuous.measurable.comp (message_meas q hd h)
  have Z : (⟨(poisson d).map (L ∘ messageAt d q v),inferInstance⟩ : RealLaw) = project (joint d q v) L := by
    generalize project (joint d q v) L = z at j ⊢
    cases z; simp_all only
  rw [Z]

omit [Fintype I] in
lemma coordinate_law (i : I) :
    (joint d q v : Measure (Marks I)).map (fun z => z i) = physical d (q i) v :=
  Measure.map_map (measurable_pi_apply i) (message_meas q hd h)

lemma output :
    ((input d q v : Measure (Marks I)).prod (input d q v : Measure (Marks I))).map (update (prices q)) =
      (joint d q v : Measure (Marks I)) := by
  rw [← input_pair q hd h,Measure.map_map (mup _)
    ((input_meas q hd h false).prodMk (input_meas q hd h true))]
  refine Measure.map_congr ?_
  filter_upwards [ae_all_iff.mpr (fun i => stationary_eq hd (q i).2.1 h)] with w E
  exact funext fun i => (E i).symm

end SparseLaw.Slope.Survival.Shared
