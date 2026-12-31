module

public import SparseLaw.Slope.InsertionVariation

@[expose] public section


/-! # Quadratic error for the skipped insertion adjoint

The norm of the averaged operator difference on the original
signed direction is bounded by the sum of the first absolute log
moments. Centering is performed before integrating either input.
-/
open MeasureTheory Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival.SegmentInput
open PoissonLaw LogInsert Segment
variable (S : SegmentInput) (t : UnitSeg)

def absLog (a : RealLaw) := ∫ x, |log x| ∂a.law

def size := S.deletionCost*(absLog S.a+absLog S.b)

lemma size_nn : 0 ≤ S.size := mul_nonneg S.cost_pos.le
  (add_nonneg (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _))

def difference (f : C1) (u : ℝ) :=
  anti ((S.part t).uniform.operator.operator f).val u -
    anti (S.lists.data.branch.operator f).val u

lemma diff_le {f : C1} (h : ‖f.val‖ ≤ 1) (u : ℝ) :
    |S.difference t f u| ≤ S.deletionCost*t*|u| := by
  let K := S.deletionCost*t
  have p : 0 ≤ K := mul_nonneg S.cost_pos.le t.2.1
  let A := ((S.part t).uniform.operator.operator f).val
  let B := (S.lists.data.branch.operator f).val
  have b (x : ℝ) : |A x-B x| ≤ (K.toNNReal:ℝ) := by
    rw [Real.coe_toNNReal _ p]
    exact (S.variation t f x).trans (mul_le_of_le_one_right p h)
  have e := diff_bound (K := K.toNNReal)
    (f := S.difference t f) (fun x => (anti_deriv A x).sub (anti_deriv B x)) b u 0
  rw [Real.coe_toNNReal _ p,show S.difference t f 0 = 0 by simp [difference],sub_zero,sub_zero] at e
  exact e

lemma on_input {n : ℕ} (f : Weak.UnitTest n) {a : RealLaw} (l : Integrable log a.law) :
    |Weak.eval f (((S.part t).action n).adjoint (centredLaw n a)) -
      Weak.eval f ((S.lists.data.transport n).adjoint (centredLaw n a))| ≤
        S.deletionCost*t*absLog a := by
  have i : Integrable (fun x => x) (a.law.map log) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable measurable_log.aemeasurable).mpr l
  rw [centredLaw,Branch.Acts.evaluate _ i,Branch.Acts.evaluate _ i,
    integral_map measurable_log.aemeasurable (anti_cont _).aestronglyMeasurable,
    integral_map measurable_log.aemeasurable (anti_cont _).aestronglyMeasurable,
    ← integral_sub (ianti l _) (ianti l _),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (l.abs.const_mul (S.deletionCost*t))
    (.of_forall fun x => S.diff_le t (f := f.k) (f.k.val_le.trans f.unit.test_bound)
      (log x))).trans_eq ?_
  exact integral_const_mul _ _

def D (n : ℕ) := (S.lists.data.transport n).adjoint (centredLaw n S.b-centredLaw n S.a)

lemma averaged_error (h : Integrable log S.a.law) (j : Integrable log S.b.law) (n : ℕ) :
    ‖((S.part t).action n).adjoint (centredLaw n S.b-centredLaw n S.a) - S.D n‖ ≤
      S.size*t := by
  apply Weak.norm_le (mul_nonneg S.size_nn t.2.1)
  intro f
  unfold D
  rw [map_sub,map_sub,map_sub,map_sub,map_sub,Real.norm_eq_abs,sub_sub_sub_comm]
  exact ((abs_sub _ _).trans (add_le_add (S.on_input t f j) (S.on_input t f h))).trans_eq
    (by unfold size; ring)

lemma mixed_law (h : Integrable log S.a.law) (j : Integrable log S.b.law) (n : ℕ) :
    centredLaw n (S.part t).b - centredLaw n S.a =
      (t:ℝ) • (centredLaw n S.b-centredLaw n S.a) := by
  have l : Integrable log (S.part t).b.law := integrable_add_measure.mpr
    ⟨h.smul_measure ENNReal.ofReal_ne_top,j.smul_measure ENNReal.ofReal_ne_top⟩
  apply Weak.ext
  intro f
  rw [map_sub,map_smul,map_sub,read_law f l,read_law f h,read_law f j,smul_eq_mul]
  change (∫ x, anti f.k.val (log x) ∂(blend S.a S.b t).law) - _ = _
  rw [blend_integral _ _ _ (ianti h _) (ianti j _)]
  unfold live
  ring

theorem remainder (h : Integrable log S.a.law) (j : Integrable log S.b.law) (n : ℕ) :
    ‖centredLaw n (S.part t).later.update - centredLaw n S.lists.update -
      (t:ℝ) • S.D n‖ ≤ S.size*(t:ℝ)^2 := by
  have l : Integrable log (S.part t).b.law := integrable_add_measure.mpr
    ⟨h.smul_measure ENNReal.ofReal_ne_top,j.smul_measure ENNReal.ofReal_ne_top⟩
  change ‖centredLaw n (S.part t).later.update - centredLaw n (S.part t).lists.update - _‖ ≤ _
  rw [(S.part t).secant h l,show (S.part t).a = S.a from rfl,S.mixed_law t h j,map_smul,← smul_sub,norm_smul,
    Real.norm_of_nonneg t.2.1]
  exact (mul_le_mul_of_nonneg_left (S.averaged_error t h j n) t.2.1).trans_eq (by ring)

end SparseLaw.Slope.Survival.SegmentInput
