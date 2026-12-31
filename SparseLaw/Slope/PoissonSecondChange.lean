module

public import SparseLaw.Slope.PoissonDelete

@[expose] public section


/-! # Second deletion and the limit of a short segment average -/
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open Weak PoissonLaw Survival Segment Inward
variable (L : Lists) (U V : LogProb) {K t u : ℝ} {H : Sums → ℝ}

lemma meanPair_integral (i : Integrable H (L.meanPair U V t u)) :
    (∫ z, H z ∂L.meanPair U V t u) =
      ∫ w : UnitSeg, ∫ z, H z ∂inputPair L.d 0 (blend (L.rawPath U V t) (L.rawPath U V u) w) :=
  Kernel.integral_comp (η := pairs L.d (L.rawPath U V t) (L.rawPath U V u))
    (κ := Kernel.const Unit (volume : Measure UnitSeg)) (a := ()) i

lemma meanPair_nn (t u : ℝ) : ∀ᵐ z ∂L.meanPair U V t u, 0 ≤ z.1 ∧ 0 ≤ z.2 := by
  have l (w : UnitSeg) := input_nn L.d le_rfl (blend_nn
    (L.along U V t).full_nn (L.along U V u).full_nn w)
  change ∀ᵐ z ∂(pairs L.d (L.rawPath U V t) (L.rawPath U V u) ∘ₖ
    Kernel.const Unit (volume : Measure UnitSeg)) (), _
  rw [Kernel.comp_apply,Kernel.const_apply,ae_iff,Measure.bind_apply _ (pairs L.d (L.rawPath U V t) (L.rawPath U V u)).measurable.aemeasurable]
  · exact lintegral_eq_zero_of_ae_eq_zero (.of_forall fun w => ae_iff.mp
      ((Measure.quasiMeasurePreserving_fst.ae (l w)).and (Measure.quasiMeasurePreserving_snd.ae (l w))))
  exact (show MeasurableSet {z : Sums | 0 ≤ z.1 ∧ 0 ≤ z.2} by simp only [ofPred_and]; measurability).compl

lemma nearby_mean (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (h : ∀ z, |H z| ≤ K) (m : Measurable H) :
    |(∫ z, H z ∂L.meanPair U V t u) - ∫ z, H z ∂(L.along U V t).pair| ≤
      L.d*(L.s*|u-t| *(4*K)) := by
  let A := L.rawPath U V t
  let C := L.rawPath U V u
  let g (w : UnitSeg) := ∫ z, H z ∂inputPair L.d 0 (blend A C w)
  have i : Integrable H (L.meanPair U V t u) := .of_bound m.aestronglyMeasurable K (.of_forall h)
  have a : Integrable g (volume : Measure UnitSeg) := by
    change Integrable H ((pairs L.d A C ∘ₖ Kernel.const Unit (volume : Measure UnitSeg)) ()) at i
    exact i.integral_comp
  rw [L.meanPair_integral U V i,L.pair_eq]
  let Z := ∫ z, H z ∂inputPair L.d 0 A
  change |(∫ w, g w)-Z| ≤ _
  rw [show (∫ w : UnitSeg, g w)-Z = ∫ w, g w-Z by
    rw [integral_sub a (integrable_const _),integral_const,probReal_univ,one_smul]]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := L.d*(L.s*|u-t| *(4*K))) ?_).trans_eq (by simp)
  refine .of_forall fun w => ?_
  let F := pairTest L.d (R L.d A (blend A C w)) H
  obtain ⟨mf,b⟩ := pair_test L.d (R L.d A (blend A C w)) m h
  have j (ρ : RealLaw) : Integrable F ρ.law :=
    .of_bound mf.aestronglyMeasurable _ (.of_forall b)
  have e (P : LogProb) : |∫ x, F x ∂P.live.law| ≤ 2*K :=
    (norm_integral_le_of_norm_le_const (μ := P.live.law) (f := F) (C := 2*K) (.of_forall b)).trans_eq (by simp)
  unfold g Z
  rw [pair_change L.d A _ m h,Real.norm_eq_abs,abs_mul,abs_of_pos L.dp]
  apply mul_le_mul_of_nonneg_left _ L.dp.le
  rw [blend_integral A C w (j _) (j _)]
  change |(1-w.val)*(∫ x, F x ∂(L.rawPath U V t).law)+w.val*(∫ x, F x ∂(L.rawPath U V u).law)-
    (∫ x, F x ∂(L.rawPath U V t).law)| ≤ _
  rw [L.raw_test U V ht mf b,L.raw_test U V hu mf b]
  have l := ((abs_sub _ _).trans (add_le_add (e V) (e U))).trans_eq (by ring :
    2*K+2*K=4*K)
  refine le_trans (le_of_eq (congrArg abs (show _ = L.s*(u-t)*
    (w.val*((∫ x, F x ∂V.live.law)-(∫ x, F x ∂U.live.law))) by ring))) ?_
  rw [abs_mul,abs_mul,abs_of_pos L.hs,abs_mul,abs_of_nonneg w.2.1]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) w.2.2).trans l)
    (mul_nonneg L.hs.le (abs_nonneg _))

end SparseLaw.Slope.LogInsert.Lists
