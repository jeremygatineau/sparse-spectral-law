module

public import SparseLaw.Slope.PowerBounds

@[expose] public section


/-! # The logarithm is integrable at the actual surviving laws -/
open MeasureTheory Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Base
open PoissonLaw Survival
variable (b : Base)

theorem log_int : Integrable log b.a.law := by
  obtain ⟨r,hr,i,j⟩ := b.powers
  have p := hr.1
  refine Integrable.mono' ((i.add j).div_const r) measurable_log.aestronglyMeasurable ?_
  filter_upwards [b.law.nonneg] with x hx
  change ‖log x‖ ≤ (x^r+x^(-r))/r
  rcases hx.eq_or_lt with h|h
  · rw [← h,log_zero,norm_zero]
    exact div_nonneg (add_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg le_rfl _)) p.le
  have u := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h r)
  have v := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h (-r))
  rw [Real.log_rpow h] at u v
  rw [Real.norm_eq_abs,le_div_iff₀ p,show |log x| *r=|log x*r| by rw [abs_mul,abs_of_pos p]]
  exact abs_le.mpr ⟨by linarith [Real.rpow_nonneg h.le r],by linarith [Real.rpow_nonneg h.le (-r)]⟩

theorem live_log_int {s : ℝ} {z : RealLaw} (h : Split s b.a z) : Integrable log z.law := by
  have i := b.log_int
  rw [h.law,integrable_add_measure,integrable_smul_measure
    (ENNReal.ofReal_pos.mpr h.pos).ne' ENNReal.ofReal_ne_top] at i
  exact i.2

end SparseLaw.Slope.LogInsert.Base
