module

public import SparseLaw.Slope.PoissonUpdate

@[expose] public section


/-! # Absolute log moments before and after the independent length -/
open MeasureTheory Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open PoissonLaw Survival Stationary Slightly
variable (L : Lists)

lemma pair_log (l : Integrable log L.z.law) :
    Integrable log (Segment.output L.d L.q L.withZero) := by
  let m := (mixture L.d 0 L.withZero).law
  have h : Integrable log m := by
    unfold m
    rw [L.split.thin]
    exact compound_log _ _ (L.live.mono fun _ t => t.le) l
  have a := (h.comp_fst m).abs
  have b := (h.comp_snd m).abs
  have c := input_nn L.d le_rfl L.full_nn
  refine (integrable_map_measure measurable_log.aestronglyMeasurable
    (measurable_message _).aemeasurable).mpr ?_
  refine (b.add (((integrable_const |log L.q|).add (a.add b)).add
    (integrable_const |log 2|))).mono' (measurable_log.comp
      (measurable_message L.q)).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae c,
    Measure.quasiMeasurePreserving_snd.ae c] with v i j
  exact (abs_log_div v.2 (L.q+v.1*v.2)).trans (add_le_add le_rfl
    ((abs_log_add L.hq.le (mul_nonneg i j)).trans
      (add_le_add (add_le_add le_rfl (abs_log_mul _ _)) le_rfl)))

lemma direct_log (l : Integrable log L.z.law) : Integrable log L.direct.law := by
  have h := L.pair_log l
  rw [L.separate,integrable_add_measure,integrable_smul_measure
    (ENNReal.ofReal_pos.mpr L.hs).ne' ENNReal.ofReal_ne_top] at h
  exact h.2

lemma vertex_log (l : Integrable log L.z.law) : Integrable log L.vertex.law := by
  have h := L.direct_log l
  rw [L.direct_eq,integrable_add_measure,integrable_smul_measure
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr L.lt)).ne' ENNReal.ofReal_ne_top] at h
  exact h.1

lemma gain_log : Integrable log L.gain.law := by
  let t := (L.d:ℝ)*L.q
  have p := neg_pos.mpr (Real.log_neg L.rp L.lt)
  change Integrable log (expo.map (Length.factor L.r t))
  refine (integrable_map_measure measurable_log.aestronglyMeasurable
    (Length.mf _ _).aemeasurable).mpr ?_
  refine ((Cubic.mean_length.1.div_const (-log L.r)).mul_const |log t|).mono'
    ((Length.mf _ _).log.aestronglyMeasurable) ?_
  filter_upwards [expo_pos] with s i
  simp only [Function.comp_apply,Length.factor,Real.norm_eq_abs,Real.log_pow,Real.log_inv,
    abs_mul,abs_neg,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (div_pos i p).le) (abs_nonneg _)

theorem update_log (l : Integrable log L.z.law) : Integrable log L.update.law := by
  refine (integrable_map_measure measurable_log.aestronglyMeasurable
    combine_meas.aemeasurable).mpr ?_
  exact (((L.vertex_log l).comp_fst L.gain.law).abs.add
    (L.gain_log.comp_snd L.vertex.law).abs).mono'
      (measurable_log.comp combine_meas).aestronglyMeasurable
      (.of_forall fun v => abs_log_mul v.1 v.2)

end SparseLaw.Slope.LogInsert.Lists
