module

public import SparseLaw.Slope.PoissonPrimitive

@[expose] public section


/-! # The original Poisson adjoint without stationarity

Apply the insertion identity to the two arbitrary full laws. Their
zero atoms agree and the two conditional output laws have finite
absolute log moments. The same centered clipping as for stationary
laws therefore applies before either endpoint is made a fixed point.
-/
open MeasureTheory Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival.SegmentInput
open PoissonLaw LogInsert Segment Stationary
variable (S : SegmentInput)

def later : Lists := { S.lists with z := S.b, live := S.hb }
def original (S : SegmentInput) :=
  ((base S.hd S.p).avg S.lists.full_nn S.later.full_nn S.p S.p.2.1 (volume : Measure UnitSeg))

lemma test_direct (L : Lists) {F : ℝ → ℝ} {K : ℝ} (m : Measurable F) (l : ∀ x, |F x| ≤ K) :
    (∫ x, F (log x) ∂output L.d L.q L.withZero) =
      (1-L.s)*F (log 0)+L.s*live L.direct F := by
  have i (ρ : Measure ℝ) [IsFiniteMeasure ρ] : Integrable (fun x => F (log x)) ρ :=
    .of_bound (m.comp measurable_log).aestronglyMeasurable K (.of_forall fun _ => l _)
  rw [L.separate,integral_add_measure ((i _).smul_measure ENNReal.ofReal_ne_top)
    ((i _).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr L.sl),ENNReal.toReal_ofReal L.hs.le,integral_dirac]
  rfl

lemma bounded_direct {F : ℝ → ℝ} {K : ℝ} (m : Measurable F) (l : ∀ x, |F x| ≤ K) :
    live S.later.direct F - live S.lists.direct F =
      live S.b (response S.original F)-live S.a (response S.original F) := by
  let g := F ∘ log
  have mg : Measurable g := m.comp measurable_log
  have lg : ∀ x, |g x| ≤ K := fun _ => l _
  have w := change S.d S.p S.lists.withZero S.later.withZero mg lg
  have t := test_direct S.later m l
  have r := test_direct S.lists m l
  change (∫ x, g x ∂output S.d S.p S.later.withZero) = (1-S.lists.s)*F (log 0)+
    S.lists.s*live S.later.direct F at t
  change (∫ x, g x ∂output S.d S.p S.lists.withZero) = (1-S.lists.s)*F (log 0)+
    S.lists.s*live S.lists.direct F at r
  rw [t,r,split_test S.later.split (inserted_meas _ _ mg _) (inserted_bound _ _ lg _),
    split_test S.lists.split (inserted_meas _ _ mg _) (inserted_bound _ _ lg _)] at w
  rw [centered (z := S.b) S.original F m l S.later.split,
    centered (z := S.a) S.original F m l S.lists.split]
  apply mul_left_cancel₀ S.lists.hs.ne'
  let D := inserted S.d S.p (R S.d S.lists.withZero S.later.withZero) g
  change _ = S.lists.s * (S.d*((∫ x, D x ∂S.b.law)-D 1) - S.d*((∫ x, D x ∂S.a.law)-D 1))
  change _ = S.d * (((1-S.lists.s)*D 0+S.lists.s*(∫ x, D x ∂S.b.law)) -
    ((1-S.lists.s)*D 0+S.lists.s*(∫ x, D x ∂S.a.law))) at w
  linear_combination w

theorem direct_adjoint (h : Integrable log S.a.law) (j : Integrable log S.b.law) (k : C1) :
    live S.later.direct (anti k.val) - live S.lists.direct (anti k.val) =
      live S.b (anti (S.original.operator k).val)-live S.a (anti (S.original.operator k).val) := by
  apply tendsto_nhds_unique
    (((cut_limit k.val (S.later.direct_log j)).sub (cut_limit k.val (S.lists.direct_log h))).congr
      (fun n => S.bounded_direct (cut_meas k.val n) (fun _ => clip_le n _)))
    ((live_resp S.original k j).sub (live_resp S.original k h))

end SparseLaw.Slope.Survival.SegmentInput
