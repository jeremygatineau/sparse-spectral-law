module

public import SparseLaw.Slope.BoundedAdjoint
public import SparseLaw.Slope.LogMoment

@[expose] public section


/-! # The law-level adjoint on log primitives

Apply the measure identity to clipped primitives first. Taking the
difference against the reference mark before removing the cutoff
leaves a uniform integrable bound depending only on the inserted log.
-/
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Segment
open PoissonLaw Survival Stationary

variable {b : Base} {s p q : ℝ} {a c y z : RealLaw}
def cut (k : Test) (n : ℕ) := clip n ∘ anti k
lemma cut_meas (k : Test) (n : ℕ) : Measurable (cut k n) :=
  (show Continuous (clip n) by unfold clip; fun_prop).measurable.comp (anti_cont k).measurable

lemma anti_le (k : Test) (x : ℝ) : |anti k x| ≤ ‖k‖ * |x| := by
  simpa using diff_bound (g := k) (K := ‖k‖₊) (anti_deriv k) (fun _ => k.norm_coe_le_norm _) x 0

lemma cut_limit (k : Test) (i : Integrable log z.law) :
    Tendsto (fun n => live z (cut k n)) atTop (𝓝 (live z (anti k))) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖k‖*|log x|)
    (fun n => ((cut_meas k n).comp measurable_log).aestronglyMeasurable) (i.abs.const_mul _)
    (fun n => .of_forall fun x => ?_) (.of_forall fun x => clip_limit _)
  have j := clip_lip n (anti k (log x)) 0
  have e : clip n 0 = 0 := by simp [clip]
  rw [e,sub_zero,sub_zero] at j
  exact j.trans (anti_le k _)

lemma resp_limit (P : Probe b) (k : C1) (t : ℝ) :
    Tendsto (fun n => response P (cut k.val n) t) atTop (𝓝 (anti (P.operator k).val t)) := by
  rw [← P.mean_diff]
  refine tendsto_integral_of_dominated_convergence (fun _ => 2*P.d*‖k.val‖*|t|)
    (fun n => (P.mdiff (cut_meas _ _) _).aestronglyMeasurable) (integrable_const _)
    (fun n => P.diff_est k.val (fun _ _ => clip_lip n _ _) t) (.of_forall fun z => ?_)
  exact Tendsto.const_mul _ (((clip_limit _).sub (clip_limit _)).add
    ((clip_limit _).sub (clip_limit _)))

lemma resp_meas (P : Probe b) (k : Test) (n : ℕ) : Measurable (response P (cut k n)) := by
  have m := cut_meas k n
  exact (show Measurable (fun u : ℝ × Point => P.diff (cut k n) u.1 u.2) by
    unfold Probe.diff Probe.x Probe.y Probe.plus Probe.minus A B Q V
    fun_prop).stronglyMeasurable.integral_prod_right'.measurable

lemma live_resp (P : Probe b) (k : C1) (i : Integrable log z.law) :
    Tendsto (fun n => live z (response P (cut k.val n))) atTop
      (𝓝 (live z (anti (P.operator k).val))) := by
  refine tendsto_integral_of_dominated_convergence (fun x => 2*P.d*‖k.val‖*|log x|)
    (fun n => ((resp_meas _ _ n).comp measurable_log).aestronglyMeasurable) (i.abs.const_mul _)
    (fun n => .of_forall fun x => ?_) (.of_forall fun x => resp_limit P k _)
  exact (norm_integral_le_of_norm_le_const
    (P.diff_est k.val (fun _ _ => clip_lip n _ _) (log x))).trans_eq (by simp)

lemma price_bound (hp : 0 < p) (hq : 0 < q) {v : Point} (h : 0 ≤ v.1 ∧ 0 ≤ v.2) :
    |log (message p v) - log (message q v)| ≤ |log p-log q| := by
  have l := Rel.exp_pair (le_refl |log p-log q|)
  rw [Real.exp_log hp,Real.exp_log hq] at l
  have s := mul_nonneg h.1 h.2
  have m := (Rel.refl (le_refl (0:ℝ)) h.2).div (l.add (Rel.refl (abs_nonneg _) s))
    (add_pos_of_pos_of_nonneg hp s) (add_pos_of_pos_of_nonneg hq s)
  rw [zero_add] at m
  exact m.log_bound (abs_nonneg _)

lemma price_limit (B : Base) (hp : 0 < p) (k : Test) :
    Tendsto (fun n => price B.d B.a B.q p (cut k n)) atTop
      (𝓝 (price B.d B.a B.q p (anti k))) := by
  have j (n : ℕ) (t : ℝ) : Measurable (fun v => cut k n (log (message t v))) :=
    (cut_meas k n).comp (measurable_log.comp (measurable_message t))
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖k‖*|log p-log B.q|)
    (fun n => ((j n p).sub (j n B.q)).aestronglyMeasurable) (integrable_const _)
    (fun n => B.nn.mono fun v h => ?_)
    (.of_forall fun _ => (clip_limit _).sub (clip_limit _))
  exact (clip_lip n _ _).trans ((diff_bound (K := ‖k‖₊) (anti_deriv k)
    (fun _ => k.norm_coe_le_norm _) _ _).trans
      (mul_le_mul_of_nonneg_left (price_bound hp B.hq h) (norm_nonneg _)))

theorem adjoint (hp : 0 < p) (hq : 0 < q) (A : Fixed b.d q 0 a.law) (C : Fixed b.d p 0 c.law)
    (H : Split s a y) (J : Split s c z) (k : C1) :
    s*(live z (anti k.val) - live y (anti k.val)) =
      s*(live z (anti ((atSegment b hp A C).operator k).val) -
        live y (anti ((atSegment b hp A C).operator k).val)) + price b.d a q p (anti k.val) := by
  have nz {m n : RealLaw} (h : Split s m n) : m.law ≠ Measure.dirac 0 := by
    intro e
    have j := h.atom
    rw [e,Measure.dirac_apply_of_mem (mem_singleton _)] at j
    exact (ENNReal.ofReal_lt_one.mpr (sub_lt_self 1 h.pos)).ne j.symm
  let B : Base := ⟨b.d,q,a,b.hd,hq,A,nz H⟩
  let D : Base := ⟨b.d,p,c,b.hd,hp,C,nz J⟩
  let P := atSegment b hp A C
  have iy := B.live_log_int H
  have iz := D.live_log_int J
  exact tendsto_nhds_unique ((((cut_limit k.val iz).sub (cut_limit k.val iy)).const_mul s).congr
    fun n => bounded (b := b) hp A C H J (cut_meas k.val n) (fun _ => clip_le n _))
    ((((live_resp P k iz).sub (live_resp P k iy)).const_mul s).add (price_limit B hp k.val))

end SparseLaw.Slope.LogInsert.Segment
