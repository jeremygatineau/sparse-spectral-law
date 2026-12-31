module

public import SparseLaw.Slope.PairAdjoint

@[expose] public section


/-! # Difference of two actual shortened Poisson updates

The empty residual pair contributes the translated test with weight
r to the insertion equation. The one-child event contributes exactly
the same term to the output difference. Cancel these terms and the
remaining factor 1−r.
-/
open MeasureTheory Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival.SegmentInput
open PoissonLaw LogInsert Segment
variable (S : SegmentInput)

def uniform : SegmentInput := { S with ρ := volume, prob := inferInstance }

lemma split_operator (f : C1) :
    let L := S.lists
    S.original.operator (L.expand f) =
      L.r • L.move (L.expand f) + (1-L.r) • S.uniform.operator.operator f := by
  apply C1.ext
  intro u
  have h := S.uniform.segment_action S.lists.full_nn S.later.full_nn
    S.lists.split S.later.split (S.lists.expand f) u
  change (S.original.operator (S.lists.expand f)).val u -
      S.lists.r*(S.lists.expand f).val (u-S.lists.shift) =
    (1-S.lists.r)*S.uniform.operator.L (S.lists.shortResponse (S.lists.expand f)).val u at h
  rw [S.lists.shorten_expand] at h
  exact sub_eq_iff_eq_add'.mp h

lemma live_add {z : RealLaw} (l : Integrable log z.law) (f k : C1) :
    live z (anti (f+k : C1).val) = live z (anti f.val) + live z (anti k.val) := by
  unfold live
  rw [← integral_add (ianti l f.val) (ianti l k.val)]
  exact integral_congr_ae (.of_forall fun x =>
    intervalIntegral.integral_add (f.val.continuous.intervalIntegrable _ _)
      (k.val.continuous.intervalIntegrable _ _))

theorem averaged (h : Integrable log S.a.law) (j : Integrable log S.b.law) (f : C1) :
    live S.later.update (anti f.val) - live S.lists.update (anti f.val) =
      live S.b (anti (S.uniform.operator.operator f).val) -
        live S.a (anti (S.uniform.operator.operator f).val) := by
  have e := S.direct_adjoint h j (S.lists.expand f)
  have t := S.later.shorten_law j f
  change live S.later.direct (anti (S.lists.expand f).val) =
    (1-S.lists.r)*(live S.later.update (anti f.val)-live S.lists.gain (anti f.val)) +
      S.lists.r*(live S.b (anti (S.lists.move (S.lists.expand f)).val) +
        anti (S.lists.expand f).val (0-S.lists.shift)) at t
  rw [t,S.lists.shorten_law h f,S.split_operator,live_add j,live_add h,
    linear_live,linear_live,linear_live,linear_live] at e
  rw [show S.lists.z = S.a from rfl] at e
  apply mul_left_cancel₀ (sub_pos.mpr S.lists.lt).ne'
  linear_combination e

def action (n : ℕ) := (S.lists.average S.hb (volume : Measure UnitSeg)).transport n

theorem secant (h : Integrable log S.a.law) (j : Integrable log S.b.law) (n : ℕ) :
    centredLaw n S.later.update - centredLaw n S.lists.update =
      (S.action n).adjoint (centredLaw n S.b-centredLaw n S.a) := by
  apply Weak.ext
  intro f
  have v {μ : Measure ℝ} (l : Integrable log μ) :
      Integrable (fun x => x) (μ.map log) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable measurable_log.aemeasurable).mpr l
  rw [map_sub,read_law f (S.later.update_log j),read_law f (S.lists.update_log h),
    centredLaw,centredLaw,Branch.Acts.difference _ (v j) (v h),
    integral_map measurable_log.aemeasurable (anti_cont _).aestronglyMeasurable,
    integral_map measurable_log.aemeasurable (anti_cont _).aestronglyMeasurable]
  exact S.averaged h j f.k

end SparseLaw.Slope.Survival.SegmentInput
