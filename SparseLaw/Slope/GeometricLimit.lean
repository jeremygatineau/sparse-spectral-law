module

public import SparseLaw.Slope.GeometricSample

@[expose] public section


/-! # Joint convergence of the log length multiplier -/
open MeasureTheory Set Filter Topology Real
noncomputable section
namespace SparseLaw.Slope.LogInsert.Length
open Slightly
variable {r t : ℕ → ℝ} {a : ℝ} (p : ∀ n, 0 < r n) (l : ∀ n, r n < 1)
  (R : Tendsto r atTop (𝓝 1)) (T : Tendsto (fun n => log (t n) / log (r n)) atTop (𝓝 (a/3)))

include p l R in
lemma scaled {s : ℝ} (h : 0 < s) :
    Tendsto (fun n => (index (r n) s : ℝ) * (-log (r n))) atTop (𝓝 s) := by
  have j := (Real.continuousAt_log one_ne_zero).tendsto.comp R
  have m : Tendsto (fun n => s + log (r n)) atTop (𝓝 s) := by simpa using j.const_add s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le m tendsto_const_nhds ?_ ?_
  · intro n
    have q := neg_pos.mpr (Real.log_neg (p n) (l n))
    have c := (div_lt_iff₀ q).mp (Nat.lt_floor_add_one (s/(-log (r n))))
    unfold index
    linarith
  · intro n
    have q := neg_pos.mpr (Real.log_neg (p n) (l n))
    exact (le_div_iff₀ q).mp (Nat.floor_le (div_pos h q).le)

include p l R T in
theorem limit : Tendsto (fun n => logLaw (law (r n) (t n))) atTop (𝓝 (logLaw (Cubic.lengthLaw a))) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have e (n : ℕ) : (∫ y, f y ∂(logLaw (law (r n) (t n)) : Measure ℝ)) =
      ∫ s, f (log (factor (r n) (t n) s)) ∂expo := by
    change (∫ y, f y ∂((expo.map (factor (r n) (t n))).map log)) = _
    rw [Measure.map_map measurable_log (mf _ _),
      integral_map (measurable_log.comp (mf _ _)).aemeasurable f.continuous.aestronglyMeasurable]
    rfl
  have b : (∫ y, f y ∂(logLaw (Cubic.lengthLaw a) : Measure ℝ)) =
      ∫ s, f (a/3*s) ∂expo := by
    change (∫ y, f y ∂((expo.map (fun s => exp (a/3*s))).map log)) = _
    rw [Measure.map_map measurable_log (by fun_prop),integral_map
      (measurable_log.comp (by fun_prop)).aemeasurable f.continuous.aestronglyMeasurable]
    simp
  simp only [e,b]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (f.continuous.measurable.comp (mf _ _).log).aestronglyMeasurable)
    (integrable_const _) (fun _ => .of_forall fun _ => f.norm_coe_le_norm _) ?_
  filter_upwards [expo_pos] with s h
  apply f.continuous.continuousAt.tendsto.comp
  refine (T.mul (scaled p l R h)).congr fun n => ?_
  simp only [factor,log_pow,log_inv]
  have w := (Real.log_neg (p n) (l n)).ne
  field_simp

end SparseLaw.Slope.LogInsert.Length
