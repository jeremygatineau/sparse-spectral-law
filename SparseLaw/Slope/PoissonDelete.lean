module

public import SparseLaw.Slope.PoissonLawChange

@[expose] public section


/-! # The signed deletion identity at two points of any probability segment -/
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
open Weak PoissonLaw Survival Segment

lemma Inward.expand_int {K : ℝ} {H : Sums → ℝ} (d : ℝ≥0) (h : ∀ z, |H z| ≤ K) (m : Measurable H) (P : Measure Sums)
    [IsProbabilityMeasure P] (a : RealLaw) :
    Integrable (fun z => ∫ t, Inward.expand d H z t ∂a.law) P := by
  have g : Measurable (fun w : Sums × ℝ => Inward.expand d H w.1 w.2) :=
    (m.comp (measurable_fst.add ((m_move _ true).comp measurable_snd))).add
      (m.comp (measurable_fst.add ((m_move _ false).comp measurable_snd)))
  exact .of_bound g.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (2*K)
    (.of_forall fun z => (norm_integral_le_of_norm_le_const (C := 2*K)
      (f := Inward.expand d H z) (.of_forall (Inward.expand_bound d h z))).trans_eq (by simp))

namespace Lists
open Weak PoissonLaw Survival Segment Inward
variable (L : Lists) (U V : LogProb)

def along (t : ℝ) := L.atLaw (U.blend V t)
def rawPath (t : ℝ) := (L.along U V t).withZero
def meanPair (t u : ℝ) := R L.d (L.rawPath U V t) (L.rawPath U V u)
instance (t u : ℝ) : IsProbabilityMeasure (L.meanPair U V t u) := by unfold meanPair; infer_instance

variable {K t u : ℝ} {H : Sums → ℝ}
lemma raw_test (ht : t ∈ Icc (0:ℝ) 1) {F : ℝ → ℝ} (m : Measurable F) (l : ∀ x, |F x| ≤ K) :
    (∫ x, F x ∂(L.rawPath U V t).law) =
      (1-L.s)*F 0 + L.s*((1-t)*(∫ x, F x ∂U.live.law)+t*(∫ x, F x ∂V.live.law)) := by
  have e : (U.blend V t).live.law = (blend U.live V.live ⟨t,ht⟩).law := by
    change (U.blend V t).law.map exp = _
    rw [U.blend_law V ht,Measure.map_add _ _ measurable_exp,
      Measure.map_smul _ measurable_exp.aemeasurable,Measure.map_smul _ measurable_exp.aemeasurable]
    rfl
  have i (P : LogProb) : Integrable F P.live.law := .of_bound m.aestronglyMeasurable K (.of_forall l)
  rw [rawPath,split_test (L.along U V t).split m l]
  change (1-L.s)*F 0 + L.s*(∫ x, F x ∂(U.blend V t).live.law) = _
  rw [e,blend_integral _ _ _ (i U) (i V)]

lemma pair_eq (t : ℝ) : (L.along U V t).pair = inputPair L.d 0 (L.rawPath U V t) := by
  let A := L.along U V t
  change A.inputs.prod A.inputs = inputPair A.d 0 A.withZero
  rw [inputPair,A.split.thin]
  rfl

theorem deletion (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (h : ∀ z, |H z| ≤ K) (m : Measurable H) :
    (∫ z, H z ∂(L.along U V u).pair) - (∫ z, H z ∂(L.along U V t).pair) =
      (u-t)*(L.d*L.s)*(∫ z, Inward.step L.d H (U.pair V) z ∂L.meanPair U V t u) := by
  let P := L.meanPair U V t u
  let A := L.rawPath U V t
  let C := L.rawPath U V u
  have e := congrArg (fun μ : Measure Sums => ∫ z, H z ∂μ) (insertion L.d A C)
  have i (μ : Measure Sums) [IsFiniteMeasure μ] : Integrable H μ :=
    .of_bound m.aestronglyMeasurable K (.of_forall h)
  rw [integral_add_measure (i _) (i _),integral_add_measure (i _) (i _),
    integral_smul_measure,integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul,smul_eq_mul,
    conv_read L.d _ _ h m,conv_read L.d _ _ h m] at e
  have j : (∫ z, ∫ x, Inward.expand L.d H z x ∂C.law ∂P) -
      (∫ z, ∫ x, Inward.expand L.d H z x ∂A.law ∂P) =
      (u-t)*L.s*(∫ z, Inward.step L.d H (U.pair V) z ∂P) := by
    rw [← integral_sub (expand_int L.d h m P C) (expand_int L.d h m P A),← integral_const_mul]
    apply integral_congr_ae
    refine .of_forall fun z => ?_
    dsimp only [C,A]
    rw [L.raw_test U V hu (Inward.expand_meas L.d m z) (Inward.expand_bound L.d h z),
      L.raw_test U V ht (Inward.expand_meas L.d m z) (Inward.expand_bound L.d h z),
      expanded L.d U z h m,expanded L.d V z h m]
    unfold Inward.step LogPair.applyDiff LogProb.pair
    dsimp only
    ring
  rw [L.pair_eq,L.pair_eq]
  change (∫ z, H z ∂inputPair L.d 0 C) - (∫ z, H z ∂inputPair L.d 0 A) =
    (u-t)*(L.d*L.s)*(∫ z, Inward.step L.d H (U.pair V) z ∂P)
  dsimp only [P,A,C,meanPair] at j ⊢
  linear_combination L.d*j + e

end Lists
end SparseLaw.Slope.LogInsert
