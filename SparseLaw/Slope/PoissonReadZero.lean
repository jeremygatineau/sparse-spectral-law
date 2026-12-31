module

public import SparseLaw.Slope.PoissonRead
public import SparseLaw.Slope.PoissonMoment

@[expose] public section


/-! # Zeroth reading on actual clipped Poisson inputs -/
open MeasureTheory Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open Weak Slightly PoissonLaw Survival Inward
variable (L : Lists)

lemma update_read (f : Test) (h : Integrable log L.z.law) :
    Segment.live L.update (anti f) =
      ∫ u, ∫ v, anti f (log (u*v)) ∂L.gain.law ∂L.vertex.law := by
  have m : Measurable (fun x => anti f (log x)) := (anti_cont f).measurable.comp measurable_log
  have i := (integrable_map_measure m.aestronglyMeasurable combine_meas.aemeasurable).mp
    (Segment.ianti (L.update_log h) f)
  change (∫ u, anti f (log u) ∂(L.vertex.law.prod L.gain.law).map combine) = _
  rw [integral_map combine_meas.aemeasurable m.aestronglyMeasurable]
  exact integral_prod _ i

lemma read_kept {x : ℝ} (e : price (L.d-1) x = L.q) (f : Test) (h : Integrable log L.z.law) :
    (∫ z, ∫ s, logRead f 0 L.d L.r s x z ∂expo ∂L.kept) =
      (L.s*(1-L.r))*Segment.live L.update (anti f) := by
  let F := fun u => ∫ v, anti f (log (u*v)) ∂L.gain.law
  have m : Measurable F :=
    (show Measurable (fun z : ℝ × ℝ => anti f (log (z.1*z.2))) from
      (anti_cont f).measurable.comp (measurable_fst.mul measurable_snd).log).stronglyMeasurable.integral_prod_right'.measurable
  have t : (∫ z, F (ratioAt L.q z) ∂L.kept) = (L.s*(1-L.r))*Segment.live L.update (anti f) := by
    have a : Measurable (ratioAt L.q) := by unfold ratioAt; fun_prop
    rw [← integral_map a.aemeasurable m.aestronglyMeasurable,L.kept_map,integral_smul_measure,
      smul_eq_mul,ENNReal.toReal_ofReal (mul_pos L.hs (sub_pos.mpr L.lt)).le,L.update_read f h]
  refine Eq.trans (integral_congr_ae ?_) t
  filter_upwards [L.kept_valid] with z b
  change _ = ∫ v, anti f (log (ratioAt L.q z*v)) ∂expo.map (Length.factor L.r (L.d*L.q))
  rw [integral_map (f := fun v => anti f (log (ratioAt L.q z*v))) (Length.mf _ _).aemeasurable
    ((anti_cont f).measurable.comp (measurable_const.mul measurable_id).log).aestronglyMeasurable]
  apply integral_congr_ae
  refine .of_forall fun s => ?_
  have p := L.hq
  have d := L.dp
  have c : 0 < Length.factor L.r (L.d*L.q) s := by unfold Length.factor; positivity
  have a : 0 < L.q+z.2*z.1 := add_pos_of_pos_of_nonneg p (mul_nonneg b.2 b.1.le)
  simp only [logRead,b.1.ne',↓reduceIte,iteratedDeriv_zero,Inward.output,Inward.shift,e,ratioAt,
    log_mul (div_pos b.1 a).ne' c.ne',log_div b.1.ne' a.ne',mul_comm z.1 z.2]
  congr 1
  ring

theorem J_zero (f : Test) (x : ℝ) (P : LogProb)
    (e : price (L.d-1) x = L.q) :
    L.J f 0 x P [] = Segment.live (L.atLaw P).update (anti f) := by
  simp only [J,List.length_nil,sumSides,List.map_nil,choices,applySlots,residual]
  erw [(L.atLaw P).read_kept e f P.logs]
  change L.factor 0 * (L.s*(1-L.r)*_) = _
  rw [← mul_assoc,factor,pow_zero,div_mul_cancel₀ _ (mul_pos L.hs (sub_pos.mpr L.lt)).ne',one_mul]

theorem radialJ_zero (x : ℝ) (P : LogProb) (e : price (L.d-1) x = L.q) :
    L.radialJ 0 x P [] = (L.s/((L.d:ℝ)-1))^2 * radial L.q (L.atLaw P).positive := by
  let T := L.atLaw P
  have t := T.positive_split.radial T.hq
  have g : (mixture T.d 0 T.withZero).law = T.inputs := T.split.thin _ _
  unfold radial at t
  rw [g] at t
  simp only [radialJ,List.length_nil,pow_zero,sumSides,List.map_nil,choices,applySlots,
    ↓reduceIte,radialRead,iteratedDeriv_zero,e]
  change 1/((L.d:ℝ)-1)^2*(∫ z, Survival.mass T.q z ∂T.inputs.prod T.inputs) = _
  rw [t,div_pow]
  change 1/((L.d:ℝ)-1)^2*(L.s^2*radial L.q T.positive) =
    L.s^2/((L.d:ℝ)-1)^2*radial L.q T.positive
  ring

end SparseLaw.Slope.LogInsert.Lists
