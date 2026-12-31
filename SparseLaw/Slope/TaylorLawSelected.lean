module

public import SparseLaw.Slope.TaylorLawInsertion
public import SparseLaw.Slope.SupercriticalWindow
public import SparseLaw.Slope.WindowValue

@[expose] public section


/-! # The actual shortened equation and radial read at selected laws -/
open MeasureTheory Set Real Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
open Weak Survival PoissonLaw Stationary Stationary.Tree Slightly

lemma Lists.skip_update (L : Lists) :
    L.update.law = skipLaw L.d L.q L.r L.vertex := by
  change (L.vertex.law.prod (Length.law L.r (L.d*L.q)).law).map Lists.combine = _
  rw [Length.distribution L.rp L.lt,Measure.prod_sum_right,Measure.map_sum Lists.combine_meas.aemeasurable,
    skipLaw]
  congr 1
  funext i
  rw [Measure.prod_smul_right,Measure.prod_dirac,Measure.map_smul _ Lists.combine_meas.aemeasurable,
    Measure.map_map Lists.combine_meas (by fun_prop)]
  simp only [Function.comp_def,Lists.combine,mul_comm]

lemma Lists.update_fixed (L : Lists) (h : Fixed L.d L.q 0 L.withZero.law) :
    L.update.law = L.z.law := by
  have e : L.z.law = L.direct.law := L.split.retain h L.positive_split
  rw [L.skip_update]
  exact ((geometric_iff (z := L.z) (o := L.vertex) L.lt).mp (e.trans L.direct_eq)).symm

namespace Nodes
variable {d : ℝ≥0} (hd : 1 < (d:ℝ)) (q : Price)

def selected : LogProb :=
  ⟨(liveLaw hd q).law.map log,
    (Measure.isProbabilityMeasure_map_iff measurable_log.aemeasurable).mpr inferInstance,
    (integrable_map_measure measurable_id.aestronglyMeasurable measurable_log.aemeasurable).mpr
      ((base hd q).live_log_int (live_spec hd q))⟩

lemma real_ext {a b : RealLaw} (e : a.law = b.law) : a = b := by
  cases a; cases b; simp_all only

lemma selected_live : (selected hd q).live = liveLaw hd q := by
  apply real_ext
  change ((liveLaw hd q).law.map log).map exp = _
  rw [Measure.map_map measurable_exp measurable_log]
  exact (Measure.map_congr ((live_spec hd q).active.mono fun _ p => exp_log p)).trans Measure.map_id

lemma selected_segment (w : Price) :
    segmentAt hd q (selected hd w) (selected hd q) = path hd w q := by
  simp only [segmentAt,path,selected_live]

lemma selected_lists (w : Price) :
    (path hd w q).lists.atLaw (selected hd q) = (path hd q q).lists := by
  simp only [Lists.atLaw,selected_live,path,SegmentInput.lists]

lemma selected_fixed_read {x : ℝ} (e : Inward.price (d-1) x = q) {n : ℕ} (f : UnitTest n) :
    (path hd q q).lists.J f.k.val 0 x (selected hd q) [] =
      eval f (markLaw n (selected hd q)) := by
  rw [Lists.J_zero _ _ _ _ e,selected_lists hd q q,← centre_live,selected_live,
    Segment.read_law f ((base hd q).live_log_int (live_spec hd q))]
  have m : (path hd q q).lists.update = liveLaw hd q :=
    real_ext (Lists.update_fixed _ (selected_fixed hd q))
  rw [m]

lemma full_radial :
    Survival.radial q (mixture d 0 (law hd q)) = 1 - Segment.meanRead d (law hd q) q := by
  unfold Survival.radial Segment.meanRead
  rw [← show (∫ _z, (1:ℝ) ∂inputPair d 0 (law hd q)) = 1 by simp,← integral_sub (integrable_const _)
    (Segment.read_int _ _ q.2.1)]
  apply integral_congr_ae
  have h := input_nn d le_rfl (spec hd q).1.1.nonneg
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,Measure.quasiMeasurePreserving_snd.ae h]
    with v i k
  have l := mul_nonneg i k
  have m := add_pos_of_pos_of_nonneg q.2.1 l
  rw [Survival.mass,Segment.read,max_eq_right l]
  field_simp
  ring

lemma selected_radial_read {x : ℝ} (e : Inward.price (d-1) x = q)
    {μ : ℝ≥0 → Measure ℂ} [∀ a, IsProbabilityMeasure (μ a)]
    (hμ : SpectralEdge.ModelEdge.Weak d (μ d)) :
    (path hd q q).lists.radialJ 0 x (selected hd q) [] = radialWindow μ (d,x) := by
  let L := (path hd q q).lists
  have j : L.withZero = law hd q := real_ext (live_spec hd q).law.symm
  have r := L.positive_split.radial L.hq
  change Survival.radial q (mixture d 0 L.withZero) = L.s^2 * Survival.radial q L.positive at r
  rw [j,full_radial hd q] at r
  rw [Lists.radialJ_zero _ _ _ e,selected_lists hd q q]
  simp only [radialWindow,hd.ne',ite_false,Real.toNNReal_coe,
    show 1-((d:ℝ)-1)*x = q from e,matches_radial hd hμ q,r]
  change (L.s/((d:ℝ)-1))^2 * Survival.radial q L.positive =
    L.s^2 * Survival.radial q L.positive / ((d:ℝ)-1)^2
  rw [div_pow]
  ring

end Nodes
end SparseLaw.Slope.LogInsert
