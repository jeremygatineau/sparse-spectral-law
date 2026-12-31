module

public import SparseLaw.Tree.Realization

@[expose] public section


/-! Coordinates for a Poisson star. Each side records its degree and an infinite
list of independent environments, of which only the initial segment is used.
The two sides can be packed back into the coordinates of Tree.stationary.
An edge is viewed from its tail and from its head in reverse orientation. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Flow
open Stationary Stationary.Tree

abbrev Side := ℕ × (ℕ → Env)
abbrev Star := Side × Side
abbrev Edge := Env × Env
abbrev lists (d : ℝ≥0) := envMeasure (poisson d)
abbrev sides (d : ℝ≥0) := (poissonMeasure d).prod (lists d)
abbrev roots (d : ℝ≥0) := (sides d).prod (sides d)
abbrev edges (d : ℝ≥0) := (poisson d).prod (poisson d)

/-- Split the two iid lists off the root. -/
def unpackSide (w : Env) : Side := (w 0, fun i => readAt (childIndex i) w)
def unpack (w : Env) : Star :=
  (unpackSide (readAt (sideIndex false) w), unpackSide (readAt (sideIndex true) w))

def packSide (s : Side) : Env
  | 0 => s.1
  | n+1 => s.2 (Nat.unpair n).1 (Nat.unpair n).2

/-- Interleave the two sides, matching the addresses in Tree.TwoType. -/
def pack (w : Star) : Env := fun i =>
  if i % 2 = 0 then packSide w.1 (i/2) else packSide w.2 (i/2)

@[fun_prop] lemma measurable_unpackSide : Measurable unpackSide :=
  (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun _ => measurable_readAt _)

@[fun_prop] lemma measurable_unpack : Measurable unpack :=
  (measurable_unpackSide.comp (measurable_readAt _)).prodMk
    (measurable_unpackSide.comp (measurable_readAt _))

@[fun_prop] lemma measurable_packSide : Measurable packSide := by
  apply measurable_pi_iff.mpr
  rintro (_ | n)
  · exact measurable_fst
  · simp only [packSide]; fun_prop

@[fun_prop] lemma measurable_pack : Measurable pack := by
  apply measurable_pi_iff.mpr
  intro i
  unfold pack
  split <;> fun_prop

@[simp] lemma packSide_unpackSide (w : Env) : packSide (unpackSide w) = w := by
  funext i
  cases i <;> simp [packSide, unpackSide, readAt, childIndex]

@[simp] lemma pack_unpack (w : Env) : pack (unpack w) = w := by
  funext i
  simp only [pack, unpack, packSide_unpackSide, readAt, sideIndex, Bool.toNat_false, Bool.toNat_true]
  split <;> congr 1 <;> omega

lemma unpackSide_preserving (d : ℝ≥0) : MeasurePreserving unpackSide (poisson d) (sides d) := by
  let c := fun w : Env => fun i => readAt (childIndex i) w
  have mc : Measurable c := measurable_pi_iff.mpr fun _ => measurable_readAt _
  have ind : IndepFun (fun w : Env => w 0) c (poisson d) :=
    (indep_readAt _ (f := fun _ => 0) (g := Nat.succ) fun _ j => (Nat.succ_ne_zero j).symm).comp
      (φ := fun v : Env => v 0) (ψ := fun v i => readAt (Nat.pair i) v)
      (by fun_prop) (measurable_pi_iff.mpr fun _ => measurable_readAt _)
  refine ⟨measurable_unpackSide, ?_⟩
  rw [show unpackSide = fun w => (w 0, c w) from rfl,
    (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable mc.aemeasurable).mp ind,
    show (poisson d).map (fun w => w 0) = poissonMeasure d from infinitePi_eval _ 0]
  congr 1
  unfold lists poisson envMeasure
  rw [← Measure.infinitePi_map_curry (fun _ _ : ℕ => poissonMeasure d),
    ← infinitePi_map_reindex (poissonMeasure d) childIndex_injective,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

lemma unpack_preserving (d : ℝ≥0) : MeasurePreserving unpack (poisson d) (roots d) := by
  have h (s) : MeasurePreserving (unpackSide ∘ readAt (sideIndex s)) (poisson d) (sides d) :=
    (unpackSide_preserving d).comp (readAt_preserving _ (sideIndex_injective s))
  refine ⟨measurable_unpack, ?_⟩
  have e := (indepFun_iff_map_prod_eq_prod_map_map (h false).measurable.aemeasurable
    (h true).measurable.aemeasurable).mp
      ((indep_sides (poissonMeasure d) false).comp measurable_unpackSide measurable_unpackSide)
  exact e.trans (congrArg₂ Measure.prod (h false).map_eq (h true).map_eq)

lemma pack_preserving (d : ℝ≥0) : MeasurePreserving pack (roots d) (poisson d) := by
  refine ⟨measurable_pack, ?_⟩
  rw [← (unpack_preserving d).map_eq, Measure.map_map measurable_pack measurable_unpack,
    show pack ∘ unpack = id from funext pack_unpack, Measure.map_id]

/-- Skip one position, retaining the relative order of all other children. -/
def skip (i j : ℕ) := if j < i then j else j+1

/-- Cut the ith outgoing edge. Swap the sides first for an incoming edge. -/
def cut (w : Star) (i : ℕ) : Edge :=
  (pack ((w.1.1 - 1, w.1.2 ∘ skip i), w.2), w.1.2 i)

@[fun_prop] lemma measurable_cut (i : ℕ) : Measurable (fun w => cut w i) := by
  simp only [cut, Function.comp_def]
  fun_prop

/-- Sum over outgoing edges. The incoming sum uses the reversed star and reversed test. -/
def incident {R : Type} [AddCommMonoid R] (f : Edge → R) (w : Star) :=
  ∑ i ∈ Finset.range w.1.1, f (cut w i)

end SparseLaw.Flow
