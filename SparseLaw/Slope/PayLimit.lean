module

public import SparseLaw.Slope.ActualDerivative

@[expose] public section


/-! # The derivative functional is continuous at a fixed zero mass

The value at zero numerator is exactly zero. Remove this atom and
pass to the logarithm of the positive numerator before taking limits.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Segment
open PoissonLaw Survival Stationary

abbrev Triple := ℝ × Point

def safePay (k : Test) (l : ℝ) (u : Triple) :=
  pay k (max l u.1) (max 0 u.2.1,exp u.2.2)

variable {p l s : ℝ} {a z : RealLaw}

lemma safe_cont (k : Test) (hl : 0 < l) : Continuous (safePay k l) := by
  have i (u : Triple) : 0 < max l u.1 + max 0 u.2.1 * exp u.2.2 :=
    add_pos_of_pos_of_nonneg (hl.trans_le (le_max_left ..))
      (mul_nonneg (le_max_left ..) (exp_pos _).le)
  unfold safePay; simp only [pay,message,(exp_pos _).ne',ite_false]
  have v : Continuous (fun u : Triple => exp u.2.2) := by fun_prop
  have a : Continuous (fun u : Triple => max 0 u.2.1 * exp u.2.2) := by fun_prop
  have f : Continuous (fun u : Triple => max l u.1 + max 0 u.2.1 * exp u.2.2) := by fun_prop
  exact (a.div (f.pow 2) (fun u => pow_ne_zero 2 (i u).ne')).sub
    ((k.continuous.comp ((v.div f (fun u => (i u).ne')).log
      (fun u => (div_pos (exp_pos _) (i u)).ne'))).div f (fun u => (i u).ne'))

def safeTest (k : Test) (hl : 0 < l) : Triple →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨_,safe_cont k hl⟩
    ((1+‖k‖)/l+(1+‖k‖)/l) fun _ _ => (dist_le_norm_add_norm _ _).trans
      (add_le_add (pay_bound k hl (le_max_left ..) ⟨le_max_left ..,(exp_pos _).le⟩)
        (pay_bound k hl (le_max_left ..) ⟨le_max_left ..,(exp_pos _).le⟩))

def trial (p : ℝ) (a z : RealLaw) := (diracProba p).prod ((pm a).prod (logLaw z))

lemma split_pay (k : Test) (hl : 0 < l) (hp : l ≤ p) (n : ∀ᵐ x ∂a.law, 0 ≤ x)
    (h : Split s a z) :
    (∫ v, pay k p v ∂a.law.prod a.law) =
      s*∫ u, safeTest k hl u ∂(trial p a z : Measure Triple) := by
  have i : Integrable (pay k p) (a.law.prod z.law) := by
    refine .of_bound (pay_meas _ _).aestronglyMeasurable ((1+‖k‖)/l) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae n,Measure.quasiMeasurePreserving_snd.ae h.active]
      with v u w using pay_bound k hl hp ⟨u,w.le⟩
  have r : (∫ u, safeTest k hl u ∂(trial p a z : Measure Triple)) =
      ∫ v, pay k p v ∂a.law.prod z.law := by
    let g (u : Point) := (u.1,log u.2)
    have e : a.law.prod (z.law.map log) = (a.law.prod z.law).map g := by
      simpa only [Measure.map_id,Prod.map_def,id_eq,g] using
        Measure.map_prod_map a.law z.law measurable_id measurable_log
    change (∫ u, safeTest k hl u ∂(Measure.dirac p).prod (a.law.prod (z.law.map log))) = _
    rw [e,Measure.dirac_prod,Measure.map_map (by fun_prop) (by unfold g; fun_prop),
      integral_map (by unfold g; fun_prop) (safeTest k hl).continuous.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae n,Measure.quasiMeasurePreserving_snd.ae h.active]
      with v u w
    change pay k (max l p) (max 0 v.1,exp (log v.2)) = pay k p v
    rw [max_eq_right hp,max_eq_right u,exp_log w]
  have I : Integrable (fun x : ℝ => x) ((a.law.prod z.law).map (pay k p)) :=
    (integrable_map_measure (by fun_prop) (pay_meas k p).aemeasurable).mpr i
  have J : Integrable (fun x : ℝ => x) (Measure.dirac (0:ℝ)) := integrable_dirac (by simp)
  rw [r,← integral_map (f := fun x : ℝ => x) (pay_meas k p).aemeasurable (by fun_prop),
    map_right _ (pay_meas _ _) (by simp [pay]) h,integral_add_measure
      (J.smul_measure ENNReal.ofReal_ne_top) (I.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_dirac,smul_zero,zero_add,integral_smul_measure,
    ENNReal.toReal_ofReal h.pos.le,smul_eq_mul,integral_map (pay_meas _ _).aemeasurable (by fun_prop)]

end SparseLaw.Slope.LogInsert.Segment
