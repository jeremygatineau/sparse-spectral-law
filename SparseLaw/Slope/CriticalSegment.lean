module

public import SparseLaw.Slope.CriticalInverse
public import SparseLaw.Slope.SegmentCounts

@[expose] public section


/-! # Uniform inverse for segment averages through the critical degree -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Critical
open PoissonLaw Slightly LogInsert

lemma blend_logs {a b : ℕ → RealLaw} {z : RealLaw}
    (h : Tendsto (fun n => logLaw (a n)) atTop (𝓝 (logLaw z)))
    (g : Tendsto (fun n => logLaw (b n)) atTop (𝓝 (logLaw z))) (v : ℕ → UnitSeg) :
    Tendsto (fun n => logLaw (blend (a n) (b n) (v n))) atTop (𝓝 (logLaw z)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let F (c : RealLaw) := ∫ x, f x ∂(logLaw c : Measure ℝ)
  have e (n : ℕ) : F (blend (a n) (b n) (v n)) =
      (1-v n)*F (a n) + v n*F (b n) := by
    have i (c : RealLaw) : Integrable f (logLaw c : Measure ℝ) :=
      .of_bound f.continuous.aestronglyMeasurable ‖f‖ (.of_forall f.norm_coe_le_norm)
    change (∫ x, f x ∂(ENNReal.ofReal (1-v n) • (a n).law +
      ENNReal.ofReal (v n) • (b n).law).map log) = _
    rw [Measure.map_add _ _ measurable_log,Measure.map_smul _ measurable_log.aemeasurable,
      Measure.map_smul _ measurable_log.aemeasurable]
    change (∫ x, f x ∂(ENNReal.ofReal (1-v n) • (logLaw (a n) : Measure ℝ) +
      ENNReal.ofReal (v n) • (logLaw (b n) : Measure ℝ))) = _
    rw [integral_add_measure ((i _).smul_measure ENNReal.ofReal_ne_top)
      ((i _).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (v n).2.2),ENNReal.toReal_ofReal (v n).2.1,
      smul_eq_mul,smul_eq_mul]
  have m : Tendsto (fun n => F (a n)) atTop (𝓝 (F z)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f
  have l : Tendsto (fun n => F (b n)) atTop (𝓝 (F z)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp g f
  have bound (n : ℕ) : F (blend (a n) (b n) (v n)) ∈
      Icc (min (F (a n)) (F (b n))) (max (F (a n)) (F (b n))) := by
    rw [e]
    exact convex_Icc (𝕜 := ℝ) _ _ ⟨min_le_left _ _,le_max_left _ _⟩
      ⟨min_le_right _ _,le_max_right _ _⟩ (sub_nonneg.mpr (v n).2.2) (v n).2.1
        (sub_add_cancel _ _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using m.min l)
    (by simpa using m.max l) (fun n => (bound n).1) (fun n => (bound n).2)

variable {x : ℝ} (P : Critical x)

/-- Both endpoints may vary arbitrarily, and the averaging probability
on the segment may change at every step. -/
theorem segment_perturb (a b : ℕ → RealLaw) (ha : ∀ n, ∀ᵐ x ∂(a n).law, 0 < x)
    (hb : ∀ n, ∀ᵐ x ∂(b n).law, 0 < x)
    (h : Tendsto (fun n => logLaw (a n)) atTop (𝓝 (logLaw (cubicLaw P.pos))))
    (g : Tendsto (fun n => logLaw (b n)) atTop (𝓝 (logLaw (cubicLaw P.pos))))
    (ρ : ℕ → Measure UnitSeg) [∀ n, IsProbabilityMeasure (ρ n)] :
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      ((P.lists n (a n) (ha n)).average (hb n) (ρ n)).Perturb
        (@Cubic.data (x-1) (fix (x-1)) (fix_fixed P.pos).prob) ε := by
  let _ := (fix_fixed P.pos).prob
  let L := fun n => P.lists n (a n) (ha n)
  let u := fun n => barycentre (ρ n)
  let M := fun n => (L n).atPoint (hb n) (u n)
  have j := P.residual_logs (fun n => blend (a n) (b n) (u n))
    (fun n => blend_pos (ha n) (hb n) (u n)) (blend_logs h g u)
  exact Cubic.perturb (fix_fixed P.pos) (fun n => (L n).average (hb n) (ρ n))
    (fun n => (M n).single) (fun n => (L n).gain) (fun n => (L n).error)
    P.degree P.q_limit j P.gain_limit_logs (fun n => (M n).single_pos)
    (fun n => (L n).gain_pos) P.error_limit (fun n => (L n).average_approx (hb n) (ρ n))

theorem segment_inverse (a b : ℕ → RealLaw) (ha : ∀ n, ∀ᵐ x ∂(a n).law, 0 < x)
    (hb : ∀ n, ∀ᵐ x ∂(b n).law, 0 < x)
    (h : Tendsto (fun n => logLaw (a n)) atTop (𝓝 (logLaw (cubicLaw P.pos))))
    (g : Tendsto (fun n => logLaw (b n)) atTop (𝓝 (logLaw (cubicLaw P.pos))))
    (ρ : ℕ → Measure UnitSeg) [∀ n, IsProbabilityMeasure (ρ n)] :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop,
      ((P.lists n (a n) (ha n)).average (hb n) (ρ n)).branch.Controlled C := by
  let _ := (fix_fixed P.pos).prob
  obtain ⟨ε,p,C,k,l⟩ := Cubic.robust (fix_fixed P.pos)
  exact ⟨C,k,(P.segment_perturb a b ha hb h g ρ ε p).mono fun n t => l _ t⟩

end SparseLaw.Slope.Survival.Critical
