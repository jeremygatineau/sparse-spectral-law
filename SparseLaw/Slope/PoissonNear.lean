module

public import SparseLaw.Slope.RetunedSums
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section


/-! # Comparing both input sums and the independent length

Above degree one the geometric probabilities have a common summable
majorant. No bound on the logarithm of a nearby mark is needed.
-/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert
open PoissonLaw Survival
namespace Lists
variable (L : Lists)

lemma gain_read (f : Test) :
    (∫ x, f x ∂(logLaw L.gain : Measure ℝ)) =
      ∑' i : ℕ, L.r^i*(1-L.r)*f (log (((L.d:ℝ)*L.q)⁻¹^i)) := by
  have i : Integrable (fun v => f (log v)) L.gain.law :=
    .of_bound (f.continuous.measurable.comp measurable_log).aestronglyMeasurable
      ‖f‖ (.of_forall fun _ => f.norm_coe_le_norm _)
  change (∫ x, f x ∂L.gain.law.map log) = _
  rw [integral_map measurable_log.aemeasurable f.continuous.aestronglyMeasurable]
  rw [gain,Length.distribution L.rp L.lt] at i ⊢
  rw [integral_sum_measure i]
  apply tsum_congr
  intro j
  rw [integral_smul_measure,integral_dirac,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal L.rp.le,ENNReal.toReal_ofReal (sub_pos.mpr L.lt).le]

variable {L} {B : ℕ → Lists}

theorem gain_limit (d : Tendsto (fun n => ((B n).d:ℝ)) atTop (𝓝 L.d))
    (q : Tendsto (fun n => (B n).q) atTop (𝓝 L.q))
    (r : Tendsto (fun n => (B n).r) atTop (𝓝 L.r)) :
    Tendsto (fun n => logLaw (B n).gain) atTop (𝓝 (logLaw L.gain)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp_rw [gain_read]
  obtain ⟨a,i,j⟩ := exists_between L.lt
  refine tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (L.rp.le.trans i.le) j).mul_right ‖f‖) (fun k => ?_) ?_
  · exact ((r.pow k).mul (r.const_sub 1)).mul
      (f.continuous.continuousAt.tendsto.comp
        ((((d.mul q).inv₀ (mul_pos L.dp L.hq).ne').pow k).log
          (pow_ne_zero _ (inv_ne_zero (mul_pos L.dp L.hq).ne'))))
  filter_upwards [r.eventually (gt_mem_nhds i)] with n v k
  rw [norm_mul,Real.norm_of_nonneg (mul_nonneg (pow_nonneg (B n).rp.le _)
    (sub_nonneg.mpr (B n).lt.le))]
  exact mul_le_mul ((mul_le_of_le_one_right (pow_nonneg (B n).rp.le k)
    (sub_le_self _ (B n).rp.le)).trans (pow_le_pow_left₀ (B n).rp.le v.le k))
    (f.norm_coe_le_norm _) (norm_nonneg _) (pow_nonneg (L.rp.le.trans i.le) _)

end Lists
end SparseLaw.Slope.LogInsert
