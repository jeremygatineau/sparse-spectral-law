module

public import SparseLaw.Slope.ShortResponse

@[expose] public section


/-! # Evaluate the signed insertion before and after the length -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open Survival PoissonLaw

variable (L : Lists)

def raw (k : Test) (u : ℝ) (z : ℝ × ℝ) :=
  same L.d L.q 1 z.1 z.2 (exp u) * k (log (A L.d L.q 1 z.1 z.2 (exp u))) -
    cross L.d L.q 1 z.1 z.2 (exp u) * k (log (B L.d L.q 1 z.1 z.2 (exp u)))

lemma raw_meas (k : Test) (u : ℝ) : Measurable (L.raw k u) := by
  unfold raw same cross A B Q V; fun_prop

lemma raw_bound (k : Test) (u : ℝ) {z : ℝ × ℝ} (a : 0 ≤ z.1) (b : 0 ≤ z.2) :
    |L.raw k u z| ≤ ‖k‖ := by
  obtain ⟨h,j,e,m⟩ := weights L.dp L.hq zero_le_one a b (exp_pos u)
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos h,abs_of_nonneg j]
  refine (add_le_add (mul_le_mul_of_nonneg_left (k.norm_coe_le_norm _) h.le)
    (mul_le_mul_of_nonneg_left (k.norm_coe_le_norm _) j)).trans ?_
  rw [← add_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (e.trans_le m)

lemma read (k : C1) (u : ℝ) (z : ℝ × ℝ) (a : 0 ≤ z.1) (b : 0 ≤ z.2) :
    (∫ v, L.data.entry false (L.shortResponse k).val u (z,v) ∂L.gain.law) =
      L.raw k.val u z := by
  let f := (L.shortResponse k).val
  let X := A L.d L.q 1 z.1 z.2 (exp u)
  let Y := B L.d L.q 1 z.1 z.2 (exp u)
  let c := same L.d L.q 1 z.1 z.2 (exp u)
  let r := cross L.d L.q 1 z.1 z.2 (exp u)
  have d := L.dp
  have q := L.hq
  have j (x : ℝ) : Integrable (fun v => f (log (v*x))) L.gain.law :=
    .of_bound (f.continuous.measurable.comp
      (measurable_id.mul measurable_const).log).aestronglyMeasurable ‖f‖ (.of_forall fun _ => f.norm_coe_le_norm _)
  have g {x : ℝ} (p : 0 < x) :
      (∫ v, f (log (v*x)) ∂L.gain.law) = k.val (log x) := by
    refine Eq.trans (integral_congr_ae ?_) (L.restore k (log x))
    filter_upwards [L.gain_pos] with v h
    simp [Real.log_mul h.ne' p.ne',add_comm,f]
  change (∫ v, c*f (log (v*X)) - r*f (log (v*Y)) ∂L.gain.law) =
    c*k.val (log X) - r*k.val (log Y)
  rw [integral_sub ((j X).const_mul c) ((j Y).const_mul r),integral_const_mul,
    integral_const_mul,g (x := X) (by unfold X A Q V; positivity)]
  rcases b.eq_or_lt with t|t
  · simp [r,cross,← t]
  · rw [g (x := Y) (by unfold Y B Q V; positivity)]

theorem after_length (k : C1) (u : ℝ) :
    L.data.branch.L (L.shortResponse k).val u =
      L.scale * ∫ z, L.raw k.val u z ∂L.both := by
  let f := (L.shortResponse k).val
  let g := L.data.entry false f u
  have a : ∀ᵐ z ∂L.both, 0 ≤ z.1 ∧ 0 ≤ z.2 :=
    ae_restrict_of_ae ((Measure.quasiMeasurePreserving_fst.ae L.nn).and
      (Measure.quasiMeasurePreserving_snd.ae L.nn))
  have i : Integrable g (L.both.prod L.gain.law) := by
    refine .of_bound (L.data.measured false f u).aestronglyMeasurable (2*‖f‖) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae a] with z hz
    obtain ⟨j,l,m⟩ := L.data.range u (z := z) hz.1 hz.2
    change |L.data.c u z*f (L.data.x u z) - L.data.b u z*f (L.data.y u z)| ≤ _
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg j,abs_of_nonneg l,two_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans
      (f.norm_coe_le_norm _)) ((mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans
        (f.norm_coe_le_norm _))
  rw [← Skipped.observe_L]
  change (∫ z, g z ∂(ENNReal.ofReal L.scale • L.both.prod L.gain.law)) = _
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal L.sp.le,integral_prod _ i]
  exact congrArg (L.scale * ·) (integral_congr_ae (a.mono fun z h => L.read k u z h.1 h.2))

end SparseLaw.Slope.LogInsert.Lists
