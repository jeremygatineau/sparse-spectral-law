module

public import SparseLaw.Slope.PoissonReadAffine
public import SparseLaw.Slope.SecondDeletion

@[expose] public section


/-! # Finite changes of paired Poisson sums in the input law -/
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
open Weak PoissonLaw Survival Segment
namespace Inward
variable {K : ℝ} {H : Sums → ℝ} (d : ℝ≥0)
def step (H : Sums → ℝ) (P : LogPair) (z : Sums) :=
  P.applyDiff (fun t => H (addMark d true z t)) +
  P.applyDiff (fun t => H (addMark d false z t))

lemma step_meas (P : LogPair) (m : Measurable H) : Measurable (step d H P) := by
  have v (i : Bool) : Measurable (fun z => P.applyDiff (fun t => H (addMark d i z t))) := by
    have g : Measurable (fun w : Sums × ℝ => H (addMark d i w.1 w.2)) := by
      apply m.comp
      unfold addMark
      cases i <;> simp <;> fun_prop
    exact (g.stronglyMeasurable.integral_prod_right' (ν := P.ν)).measurable.sub
      (g.stronglyMeasurable.integral_prod_right' (ν := P.μ)).measurable
  exact (v true).add (v false)

lemma step_bound (P : LogPair) (h : ∀ z, |H z| ≤ K) (z : Sums) :
    |step d H P z| ≤ 4*K := by
  have a (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : Bool) :
      |∫ t, H (addMark d i z t) ∂μ| ≤ K :=
    (norm_integral_le_of_norm_le_const (C := K) (f := fun t => H (addMark d i z t))
      (.of_forall fun _ => h _)).trans_eq (by simp)
  have b (i : Bool) : |P.applyDiff (fun t => H (addMark d i z t))| ≤ K+K :=
    (abs_sub _ _).trans (add_le_add (a P.ν i) (a P.μ i))
  exact (abs_add_le _ _).trans ((add_le_add (b true) (b false)).trans_eq (by ring))

lemma add_integral (P : LogProb) (z : Sums) (m : Measurable H)
    (i : Bool) :
    (∫ t, H (z+move d i t) ∂P.live.law) = ∫ t, H (addMark d i z t) ∂P.law := by
  change (∫ t, H (z+move d i t) ∂P.law.map exp) = _
  rw [integral_map (f := fun t => H (z+move d i t)) measurable_exp.aemeasurable
    (m.comp (measurable_const.add (m_move d i))).aestronglyMeasurable]
  cases z; cases i <;> simp [addMark,move,Prod.mk_add_mk]

def expand (d : ℝ≥0) (H : Sums → ℝ) (z : Sums) (t : ℝ) :=
  H (z+move d true t) + H (z+move d false t)

lemma expand_meas (m : Measurable H) (z : Sums) : Measurable (expand d H z) :=
  (m.comp (measurable_const.add (m_move d true))).add
    (m.comp (measurable_const.add (m_move d false)))

lemma expand_bound (h : ∀ z, |H z| ≤ K) (z : Sums) (t : ℝ) : |expand d H z t| ≤ 2*K :=
  (abs_add_le _ _).trans ((add_le_add (h _) (h _)).trans_eq (two_mul _).symm)

lemma expanded (P : LogProb) (z : Sums) (h : ∀ z, |H z| ≤ K) (m : Measurable H) :
    (∫ t, expand d H z t ∂P.live.law) =
      (∫ t, H (addMark d true z t) ∂P.law) + ∫ t, H (addMark d false z t) ∂P.law := by
  have j (i : Bool) : Integrable (fun t => H (z+move d i t)) P.live.law :=
    .of_bound (m.comp (measurable_const.add (m_move d i))).aestronglyMeasurable K
      (.of_forall fun _ => h _)
  unfold expand
  rw [integral_add (j true) (j false),add_integral d P z m,add_integral d P z m]

lemma conv_read (μ : Measure Sums) [IsProbabilityMeasure μ] (a : RealLaw)
    (h : ∀ z, |H z| ≤ K) (m : Measurable H) :
    (∫ z, H z ∂D d a μ) = ∫ z, ∫ t, expand d H z t ∂a.law ∂μ := by
  rw [D,integral_conv (f := H) (.of_bound m.aestronglyMeasurable K (.of_forall h))]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  have g : Measurable (fun t => H (z+t)) := m.comp (measurable_const.add measurable_id)
  have u (i : Bool) : Integrable (fun t => H (z+t)) (a.law.map (move d i)) :=
    .of_bound g.aestronglyMeasurable K (.of_forall fun _ => h _)
  dsimp only
  rw [integral_add_measure (u _) (u _),integral_map (m_move d true).aemeasurable g.aestronglyMeasurable,
    integral_map (m_move d false).aemeasurable g.aestronglyMeasurable,
    ← integral_add (f := fun t => H (z+move d true t)) (g := fun t => H (z+move d false t)) ((integrable_map_measure g.aestronglyMeasurable (m_move d true).aemeasurable).mp (u _))
      ((integrable_map_measure g.aestronglyMeasurable (m_move d false).aemeasurable).mp (u _))]
  rfl

end Inward
end SparseLaw.Slope.LogInsert
