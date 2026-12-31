module

public import SparseLaw.Slope.PoissonMoment

@[expose] public section


/-! # Shortening the output of an arbitrary input law on primitive tests

For a geometrically averaged derivative k = Gf, the primitive Ik is
the average of translated primitives after centering at the translated
origin. The corresponding constants cancel between the two endpoints.
-/
open MeasureTheory Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open PoissonLaw Survival Stationary Segment
variable (L : Lists)

lemma gain_test (l : Integrable log L.z.law) (f : C1) :
    Segment.live L.update (anti f.val) =
      Segment.live L.vertex (anti (L.expand f).val) + Segment.live L.gain (anti f.val) := by
  let F := fun z : ℝ × ℝ => anti f.val (log (combine z))
  have m : AEStronglyMeasurable (fun y => anti f.val (log y)) L.update.law :=
    ((anti_cont f.val).measurable.comp measurable_log).aestronglyMeasurable
  have i : Integrable F (L.vertex.law.prod L.gain.law) :=
    (integrable_map_measure m combine_meas.aemeasurable).mp (ianti (L.update_log l) _)
  have j := ianti L.gain_log f.val
  have t : Integrable (fun x => (∫ v, F (x,v) ∂L.gain.law)-Segment.live L.gain (anti f.val)) L.vertex.law :=
    i.integral_prod_left.sub (integrable_const _)
  have e : (fun x => (∫ v, F (x,v) ∂L.gain.law)-Segment.live L.gain (anti f.val)) =ᵐ[L.vertex.law]
      fun x => anti (L.expand f).val (log x) := by
    filter_upwards [i.prod_right_ae,L.vertex_pos] with x a p
    rw [Segment.live,← integral_sub a j,expand,← L.translation.primitive]
    apply integral_congr_ae
    filter_upwards [L.gain_pos] with v h
    simp only [F,combine,translation,Real.log_mul p.ne' h.ne',zero_add]
  have k := integral_congr_ae e
  rw [integral_sub i.integral_prod_left (integrable_const _),integral_const,probReal_univ,
    one_smul,← integral_prod _ i] at k
  change (∫ y, anti f.val (log y) ∂(L.vertex.law.prod L.gain.law).map combine) = _
  rw [integral_map combine_meas.aemeasurable (f := fun x => anti f.val (log x)) m]
  exact sub_eq_iff_eq_add.mp k

lemma move_test (k : C1) (u : ℝ) :
    anti (L.move k).val u = anti k.val (u-L.shift)-anti k.val (0-L.shift) := by
  let F := fun x => anti k.val (x-L.shift)
  have h (x : ℝ) : HasDerivAt F ((L.move k).val x) x := by
    simpa using! (anti_deriv k.val (x-L.shift)).comp x ((hasDerivAt_id' x).sub_const L.shift)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((L.move k).val.continuous.intervalIntegrable _ _)

lemma dilation (l : Integrable log L.z.law) (k : C1) :
    Integrable (fun y => anti k.val (log y)) (L.z.law.map (dilate L.d L.q)) ∧
    (∫ y, anti k.val (log y) ∂L.z.law.map (dilate L.d L.q)) =
      Segment.live L.z (anti (L.move k).val) + anti k.val (0-L.shift) := by
  have d : Measurable (dilate L.d L.q) := by unfold dilate; fun_prop
  have m : AEStronglyMeasurable (fun y => anti k.val (log y)) (L.z.law.map (dilate L.d L.q)) :=
    ((anti_cont _).measurable.comp measurable_log).aestronglyMeasurable
  have e : (fun x => anti k.val (log (dilate L.d L.q x))) =ᵐ[L.z.law]
      fun x => anti (L.move k).val (log x) + anti k.val (0-L.shift) := by
    filter_upwards [L.live] with x p
    rw [L.move_test,sub_add_cancel,dilate,Real.log_div p.ne' (mul_pos L.dp L.hq).ne']
    rfl
  have i := ianti l (L.move k).val
  refine ⟨(integrable_map_measure m d.aemeasurable).mpr
    ((i.add (integrable_const _)).congr e.symm),?_⟩
  rw [integral_map d.aemeasurable m,integral_congr_ae e,integral_add i (integrable_const _),
    integral_const,probReal_univ,one_smul]
  rfl

theorem shorten_law (l : Integrable log L.z.law) (f : C1) :
    Segment.live L.direct (anti (L.expand f).val) =
      (1-L.r)*(Segment.live L.update (anti f.val)-Segment.live L.gain (anti f.val)) +
      L.r*(Segment.live L.z (anti (L.move (L.expand f)).val) + anti (L.expand f).val (0-L.shift)) := by
  have i := ianti (L.vertex_log l) (L.expand f).val
  obtain ⟨j,t⟩ := L.dilation l (L.expand f)
  rw [L.gain_test l f,add_sub_cancel_right,← t]
  unfold Segment.live
  rw [L.direct_eq,integral_add_measure (i.smul_measure ENNReal.ofReal_ne_top)
    (j.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (sub_pos.mpr L.lt).le,ENNReal.toReal_ofReal L.rp.le]
  rfl

end SparseLaw.Slope.LogInsert.Lists
