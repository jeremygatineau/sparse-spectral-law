module

public import SparseLaw.Slope.ConditionalJetContract
public import SparseLaw.Slope.ConditionalJetSample
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! # A closed set of boundary samples on the common label space

Starting with a measurable sample of the required law on the infinite
label sequence, iterate the labelled recursion. The update preserves
the law. Closedness in L² and contraction give the required realization
without adjoining independent randomness to the limiting tree.
-/
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet.Parameters
open Stationary.Tree AmplitudeEdge

variable (P : Parameters) {ν : Measure ℝ} [IsProbabilityMeasure ν] {w t : ℝ}

abbrev Lists := Forest ℝ × Forest ℝ

def output (w t : ℝ) (z : Label × Lists) :=
  let A := ∑ i ∈ range z.1.1, z.2.1 i
  let B := ∑ i ∈ range z.1.2.1, z.2.2 i
  P.gain w z.1 * A / (1 + t*A*B)

def StationaryLaw (w t : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :=
  MeasurePreserving (P.output w t) (P.law.prod ((envMeasure ν).prod (envMeasure ν))) ν

def list (Y : Forest Label → ℝ) (z : Forest Label) (i : ℕ) := Y (readAt (childIndex i) z)

set_option maxHeartbeats 600000 in
lemma preserves (e : P.StationaryLaw w t ν) {Y : Forest Label → ℝ}
    (m : MeasurePreserving Y P.env ν) : MeasurePreserving (P.iterate w t Y) P.env ν := by
  have l : Measurable (list Y) :=
    measurable_pi_iff.mpr fun i => m.measurable.comp (measurable_readAt _)
  let V (b : Bool) := list Y ∘ readAt (sideIndex b)
  have h (b) : MeasurePreserving (V b) P.env (envMeasure ν) := by
    have k : MeasurePreserving (list Y) P.env (envMeasure ν) := by
      refine ⟨l,?_⟩
      have a := map_blocks P.law childIndex_injective m.measurable
      exact a.trans (by rw [show envMeasure P.law = P.env from rfl,m.map_eq]; rfl)
    exact k.comp (readAt_preserving P.law (sideIndex_injective b))
  have i : IndepFun (V true) (V false) P.env := (indep_sides P.law true).comp l l
  have r : MeasurePreserving (fun z => (V true z,V false z)) P.env
      ((envMeasure ν).prod (envMeasure ν)) := by
    refine ⟨(h true).measurable.prodMk (h false).measurable,?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map (h true).aemeasurable
      (h false).aemeasurable).mp i,(h true).map_eq,(h false).map_eq]
  have v := e.comp (((MeasurePreserving.id P.law).prod r).comp (root P.law))
  exact v

def boundary (ν : Measure ℝ) : Set P.Hilbert := {Z | P.env.map Z = ν}

lemma boundary_closed (ν : Measure ℝ) : IsClosed (P.boundary ν) := by
  apply IsSeqClosed.isClosed
  intro X Z h l
  have m (x : P.Hilbert) : AEMeasurable x P.env := (Lp.stronglyMeasurable x).aemeasurable
  have t := (tendstoInMeasure_of_tendsto_Lp l).tendstoInDistribution (fun i => m (X i))
  have eq (i) : P.env.map (X i) = ν := h i
  have v : TendstoInDistribution (fun i => ⇑(X i)) atTop (X 0) (fun _ => P.env) P.env :=
    tendstoInDistribution_of_identDistrib 0 (fun j =>
      ⟨m _,m _,(eq 0).trans (eq j).symm⟩) ⟨m _,m _,rfl⟩
  exact (tendstoInDistribution_unique _ t v).trans (eq 0)

omit [IsProbabilityMeasure ν] in
lemma representative (Z : P.boundary ν) : MeasurePreserving Z.val P.env ν :=
  ⟨(Lp.stronglyMeasurable _).measurable,Z.property⟩

lemma initial_law (h : MemLp id 2 ν) : Nonempty (P.boundary ν) := by
  obtain ⟨Y,m⟩ := P.sample ν
  have b : MemLp Y 2 P.env := h.comp_measurePreserving m
  exact ⟨b.toLp _,(Measure.map_congr b.coeFn_toLp).trans m.map_eq⟩

/-- The same label space works for all widths, with a threshold
depending only on the degree cap and the fourth moment bound. -/
theorem common_tree (D : ℝ≥0) (cap : 1 < (D:ℝ)) (M : ℝ) :
    ∃ τ > (0:ℝ), ∀ (P : Parameters), P.d ≤ D →
      ∀ w ∈ Icc (0:ℝ) (1/(8*D)), ∀ t, 0 ≤ t → t*fee D M ≤ τ →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], P.StationaryLaw w t ν →
        (∀ᵐ x ∂ν, 0 ≤ x) → MemLp id 4 ν → lpNorm id 4 ν ≤ M →
        ∃ Y, MeasurePreserving Y P.env ν ∧ Y =ᵐ[P.env] P.iterate w t Y := by
  obtain ⟨τ,p,b,u⟩ := nonlinear D cap M
  refine ⟨τ,p,?_⟩
  intro Q h x hx r hr small μ prob e pos mem mom
  have m := mem.mono_exponent (by norm_num : (2:ENNReal) ≤ 4)
  let : CompleteSpace (Q.boundary μ) := (Q.boundary_closed μ).completeSpace_coe
  let : Nonempty (Q.boundary μ) := Q.initial_law m
  have g (Z : Q.boundary μ) := Q.representative Z
  have mp (Z : Q.boundary μ) := Q.preserves e (g Z)
  have a (Z : Q.boundary μ) : MemLp (Q.iterate x r Z.val) 2 Q.env := m.comp_measurePreserving (mp Z)
  let T (Z : Q.boundary μ) : Q.boundary μ :=
    ⟨(a Z).toLp _,(Measure.map_congr (a Z).coeFn_toLp).trans (mp Z).map_eq⟩
  have ae (Z) : (T Z).val =ᵐ[Q.env] Q.iterate x r Z.val := (a Z).coeFn_toLp
  have contract : ContractingWith ⟨1-τ,by linarith⟩ T := by
    refine ⟨by change 1-τ < (1:ℝ); linarith,LipschitzWith.of_dist_le_mul fun A B => ?_⟩
    have i : IdentDistrib A.val B.val Q.env Q.env :=
      ⟨(g A).aemeasurable,(g B).aemeasurable,(g A).map_eq.trans (g B).map_eq.symm⟩
    have k : lpNorm A.val 4 Q.env ≤ M := by
      have v := eLpNorm_comp_measurePreserving (p := 4) mem.aestronglyMeasurable (g A)
      exact (congrArg ENNReal.toReal v).trans_le mom
    change dist (T A).val (T B).val ≤ (1-τ)*dist A.val B.val
    rw [Lp.dist_def,Lp.dist_def,eLpNorm_congr_ae ((ae A).sub (ae B)),toReal_eLpNorm,toReal_eLpNorm]
    exact u Q h x hx r hr small _ _ (g A).measurable (g B).measurable
      ((g A).quasiMeasurePreserving.ae pos) ((g B).quasiMeasurePreserving.ae pos)
      i.integral_eq (mem.comp_measurePreserving (g A)) (Lp.memLp _) k
  let X := contract.fixedPoint T
  have E := ae X
  rw [show T X = X from contract.fixedPoint_isFixedPt] at E
  exact ⟨X.val,g X,E⟩

end SparseLaw.Slightly.ConditionalJet.Parameters
