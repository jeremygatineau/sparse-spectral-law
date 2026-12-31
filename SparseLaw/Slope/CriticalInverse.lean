module

public import SparseLaw.Slope.CriticalCounts
public import SparseLaw.Slope.CriticalLogs

@[expose] public section


/-! # The signed C¹ inverse through degree one at positive x

The neighbouring laws may vary independently of the parameters. For
the selected laws the one-message limit supplies the last hypothesis.
-/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Slightly LogInsert

private def shifted (p : ℝ × ℝ) := p.2 - p.1
private lemma shift_cont : Continuous shifted := continuous_snd.sub continuous_fst

private lemma mark_logs {d : ℝ≥0} {z : RealLaw} (h : 0 < (d:ℝ)) (p : ∀ᵐ x ∂z.law, 0 < x) :
    ((diracProba (log d)).prod (logLaw z)).map shifted =
      logLaw (ResidualCounts.mark d z) := by
  apply Subtype.ext
  change ((Measure.dirac (log (d:ℝ))).prod (z.law.map log)).map shifted =
    (z.law.map (fun y : ℝ => y / d)).map log
  rw [Measure.dirac_prod,Measure.map_map shift_cont.measurable (by fun_prop),
    Measure.map_map (shift_cont.measurable.comp (by fun_prop)) measurable_log,
    Measure.map_map measurable_log (by fun_prop)]
  exact Measure.map_congr (p.mono fun _ t => (Real.log_div t.ne' h.ne').symm)

namespace Critical
variable {x : ℝ} (P : Critical x)

lemma residual_logs (Y : ℕ → RealLaw) (h : ∀ n, ∀ᵐ t ∂(Y n).law, 0 < t)
    (m : Tendsto (fun n => logLaw (Y n)) atTop (𝓝 (logLaw (cubicLaw P.pos)))) :
    Tendsto (fun n => logLaw (P.lists n (Y n) (h n)).single) atTop
      (𝓝 (logLaw (cubicLaw P.pos))) := by
  have t := (ProbabilityMeasure.continuous_prod.tendsto _).comp
    (((continuous_diracProba.tendsto _).comp
      ((Real.continuousAt_log one_ne_zero).tendsto.comp P.degree)).prodMk_nhds m)
  have l := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ t shift_cont
  have e : ((diracProba (log 1)).prod (logLaw (cubicLaw P.pos))).map shifted =
      logLaw (cubicLaw P.pos) := by
    apply Subtype.ext
    change ((Measure.dirac (log 1)).prod (logLaw (cubicLaw P.pos) : Measure ℝ)).map shifted = _
    rw [Measure.dirac_prod,Measure.map_map shift_cont.measurable (by fun_prop)]
    simp [shifted,Function.comp_def]
  rw [e] at l
  exact l.congr fun n => mark_logs (zero_lt_one.trans (P.hd n)) (h n)

theorem varying_inverse (Y : ℕ → RealLaw) (h : ∀ n, ∀ᵐ t ∂(Y n).law, 0 < t)
    (m : Tendsto (fun n => logLaw (Y n)) atTop (𝓝 (logLaw (cubicLaw P.pos)))) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, (P.lists n (Y n) (h n)).data.branch.Controlled C := by
  let _ := (fix_fixed P.pos).prob
  let L := fun n => P.lists n (Y n) (h n)
  exact Cubic.along (fix_fixed P.pos) (fun n => (L n).data) (fun n => (L n).single)
    (fun n => (L n).gain) (fun n => (L n).error) P.degree P.q_limit (P.residual_logs Y h m)
    P.gain_limit_logs (fun n => (L n).single_pos) (fun n => (L n).gain_pos)
    P.error_limit (fun n => (L n).approx)

theorem selected_inverse :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, (P.selected n).data.branch.Controlled C :=
  P.varying_inverse P.z (fun n => (P.split n).active) P.live_logs

end Critical
end SparseLaw.Slope.Survival
