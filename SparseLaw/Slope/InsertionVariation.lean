module

public import SparseLaw.Slope.SecondDeletion

@[expose] public section


/-! # Quantitative variation along any positive input segment

The original signed operator changes by at most 4d²stu on a unit
test at position u of the segment from P to (1−t)P+tQ. The same
geometric translation works for every position along the segment.
-/
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival.SegmentInput
open PoissonLaw LogInsert Segment Stationary
variable (S : SegmentInput) (t : UnitSeg)

def part : SegmentInput :=
  { S with b := blend S.a S.b t, hb := blend_pos S.ha S.hb t }

def reading (k : Test) (v : ℝ) (w : Point) := (S.d:ℝ)*S.lists.raw k v w

lemma read_change (k : Test) (v : ℝ) (u : UnitSeg) :
    |(∫ w, S.reading k v w ∂pairs S.d S.lists.withZero (S.part t).later.withZero u) -
      ∫ w, S.reading k v w ∂S.lists.pair| ≤ 4*S.d*S.lists.s*t*u*(S.d*‖k‖) := by
  let F := fun w : Point => S.reading k v (max w.1 0,max w.2 0)
  have g : Measurable (fun w : Point => (max w.1 0,max w.2 0)) := by fun_prop
  have m : Measurable F := (measurable_const (a := (S.d:ℝ))).mul
    ((S.lists.raw_meas k v).comp g)
  have b (w : Point) : |F w| ≤ S.d*‖k‖ := by
    unfold F
    rw [reading,abs_mul,abs_of_nonneg S.d.coe_nonneg]
    exact mul_le_mul_of_nonneg_left
      (S.lists.raw_bound _ _ (le_max_right _ _) (le_max_right _ _)) S.d.coe_nonneg
  have eq {a : RealLaw} (h : ∀ᵐ x ∂a.law, 0 ≤ x) :
      (∫ w, F w ∂inputPair S.d 0 a) = ∫ w, S.reading k v w ∂inputPair S.d 0 a := by
    have j := input_nn S.d le_rfl h
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae j,Measure.quasiMeasurePreserving_snd.ae j]
      with w p q
    simp only [F,max_eq_left p,max_eq_left q]
  have j := replacement S.d S.lists.split (t := t) (z := S.b) (S.part t).later.split u m b
  rw [eq (blend_nn S.lists.full_nn (S.part t).later.full_nn u),eq S.lists.full_nn] at j
  have l : inputPair S.d 0 S.lists.withZero = S.lists.pair := by
    rw [inputPair,S.lists.split.thin]
    rfl
  rw [l] at j
  exact j

lemma mean_position :
    Integrable (fun u : UnitSeg => (u:ℝ)) volume ∧
    (∫ u : UnitSeg, (u:ℝ)) = 1/2 := by
  refine ⟨.of_bound measurable_subtype_coe.aestronglyMeasurable 1
    (.of_forall fun u => by rw [Real.norm_of_nonneg u.2.1]; exact u.2.2),?_⟩
  have e := unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe
    (fun v : ℝ => v)
  rw [e,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  norm_num [integral_id]

lemma mean_change (k : C1) (v : ℝ) :
    |((S.part t).original.operator k).val v -
      ∫ w, S.reading k.val v w ∂S.lists.pair| ≤ 2*(S.d:ℝ)^2*S.lists.s*t*‖k.val‖ := by
  let T := (S.part t).uniform
  let K := 4*S.d*S.lists.s*t*(S.d*‖k.val‖)
  have h := T.integrate_test S.lists.full_nn T.later.full_nn k v
    (∫ w, S.reading k.val v w ∂S.lists.pair)
  rw [← Real.norm_eq_abs]
  refine (congrArg Norm.norm h).trans_le ((norm_integral_le_of_norm_le
    (mean_position.1.const_mul K) ?_).trans_eq ?_)
  · refine .of_forall fun u => (S.read_change t _ _ u).trans_eq ?_
    dsimp only [K]
    ring
  rw [integral_const_mul,mean_position.2]
  dsimp only [K]
  ring

def deletionCost := 2*(S.d:ℝ)^2*S.lists.s/(1-S.lists.r)

lemma cost_pos : 0 < S.deletionCost :=
  div_pos (mul_pos (mul_pos (by norm_num) (pow_pos S.lists.dp 2)) S.lists.hs)
    (sub_pos.mpr S.lists.lt)

theorem variation (k : C1) (v : ℝ) :
    |((S.part t).uniform.operator.operator k).val v -
      (S.lists.data.branch.operator k).val v| ≤ S.deletionCost*t*‖k.val‖ := by
  let L := S.lists
  have h := S.mean_change t (L.expand k) v
  have f := (S.part t).split_operator k
  have e : ((S.part t).original.operator (L.expand k)).val v =
      L.r*(L.expand k).val (v-L.shift) +
        (1-L.r)*((S.part t).uniform.operator.operator k).val v :=
    congrArg (fun g : C1 => g.val v) f
  have a : (∫ w, S.reading (L.expand k).val v w ∂L.pair) =
      L.r*(L.expand k).val (v-L.shift) +
        (1-L.r)*(L.data.branch.operator k).val v := by
    have z := L.action (L.expand k) v
    rw [L.shorten_expand] at z
    exact z
  have p := sub_pos.mpr L.lt
  rw [e,a,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos p] at h
  apply (mul_le_mul_iff_right₀ p).mp
  have l := L.hs
  have r := t.2.1
  refine h.trans ((mul_le_mul_of_nonneg_left (L.expand_bound k) (by positivity)).trans_eq ?_)
  change _ = (1-L.r)*(2*(S.d:ℝ)^2*L.s/(1-L.r)*t*‖k.val‖)
  field_simp
  unfold L
  ring

end SparseLaw.Slope.Survival.SegmentInput
