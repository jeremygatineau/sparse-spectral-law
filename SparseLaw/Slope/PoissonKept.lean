module

public import SparseLaw.Slope.PoissonSideSum

@[expose] public section


/-! # The retained Poisson pair before the length draw

The first sum is the numerator. The residual law does not depend on
price, even at zero insertions. -/
open MeasureTheory Set Real
open scoped ENNReal NNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
open PoissonLaw Survival Weak Stationary
local notation "E" => ENNReal.ofReal

def Weak.LogProb.live (P : LogProb) : RealLaw :=
  ⟨P.law.map exp,(Measure.isProbabilityMeasure_map_iff measurable_exp.aemeasurable).mpr P.prob⟩
lemma Weak.LogProb.active (P : LogProb) : ∀ᵐ x ∂P.live.law, 0 < x :=
  (ae_map_iff measurable_exp.aemeasurable measurableSet_Ioi).mpr (.of_forall exp_pos)
lemma Weak.LogProb.logs (P : LogProb) : Integrable log P.live.law := by
  apply (integrable_map_measure measurable_log.aestronglyMeasurable measurable_exp.aemeasurable).mpr
  simpa [Function.comp_def] using P.moment

namespace Lists
variable (L : Lists)
def atLaw (P : LogProb) : Lists := { L with z := P.live, live := P.active }
def intensity := L.d*L.s.toNNReal
def kept : Measure Inward.Sums :=
  E (1-L.s) • (tail L.intensity L.d L.z 2).map (fun x => (x,(0:ℝ))) +
    E L.s • (tail L.intensity L.d L.z 1).prod L.positive.law

def ratioAt (q : ℝ) (z : Inward.Sums) := z.1/(q+z.2*z.1)
lemma kept_map : L.kept.map (ratioAt L.q) = E (L.s*(1-L.r)) • L.vertex.law := by
  have m : Measurable (ratioAt L.q) := by unfold ratioAt; fun_prop
  rw [← L.vertex_eq,kept,Measure.map_add _ _ m,Measure.map_smul _ m.aemeasurable,
    Measure.map_smul _ m.aemeasurable,Measure.map_map m (by fun_prop)]
  have t : IsFiniteMeasure (tail L.intensity L.d L.z 1) := by
    rw [intensity,(L.split.positive_inputs L.dp L.surv).choose_spec.2]
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [show ratioAt L.q = message L.q ∘ Prod.swap from rfl,
    ← Measure.map_map (measurable_message _) measurable_swap,Measure.prod_swap]
  simp only [branch,Function.comp_def,Prod.swap_prod_mk,message,zero_mul,add_zero,intensity]

lemma kept_mass : L.kept univ = E (L.s*(1-L.r)) := by
  have m : Measurable (ratioAt L.q) := by unfold ratioAt; fun_prop
  have a := congrArg (fun μ : Measure ℝ => μ univ) L.kept_map
  simpa [Measure.map_apply m] using a

instance : IsFiniteMeasure L.kept := ⟨by rw [L.kept_mass]; exact ENNReal.ofReal_lt_top⟩

lemma kept_valid : ∀ᵐ z ∂L.kept, 0 < z.1 ∧ 0 ≤ z.2 := by
  have t := tail_pos L.dp L.live L.intensity
  have v : ∀ᵐ x ∂tail L.intensity L.d L.z 2, 0 < x := by
    rw [tail_succ,ae_add_measure_iff] at t
    exact t.2
  have : IsFiniteMeasure (tail L.intensity L.d L.z 1) := by
    rw [intensity,(L.split.positive_inputs L.dp L.surv).choose_spec.2]
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure ?_ _,Measure.ae_smul_measure ?_ _⟩
  · have m : Measurable (fun x : ℝ => (x,(0:ℝ))) := by fun_prop
    have a : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ 0 ≤ z.2} :=
      by simp only [ofPred_and]; exact (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_le measurable_const measurable_snd)
    exact (ae_map_iff (μ := tail L.intensity L.d L.z 2) m.aemeasurable a).mpr (v.mono fun x h => ⟨h,le_rfl⟩)
  exact (Measure.quasiMeasurePreserving_fst.ae t).and
    (Measure.quasiMeasurePreserving_snd.ae (L.positive_split.active.mono fun _ h => h.le))

end Lists
end SparseLaw.Slope.LogInsert
