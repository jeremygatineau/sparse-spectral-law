module

public import SparseLaw.Slope.CubicPrice

@[expose] public section


/-! # Isolation at degree one via the completed adjoint

The midpoint of two input laws depends continuously on the two
log laws. At equal speed the forcing vanishes and the completed
inverse identifies both laws by their characteristic functions.
-/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Cubic
open Slightly Weak

def half (μ ν : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal (1/2) • (μ : Measure ℝ) + ENNReal.ofReal (1/2) • (ν : Measure ℝ),by
    constructor
    simp only [add_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩

lemma half_limit (μ : ProbabilityMeasure ℝ) :
    Tendsto (fun z : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ => half z.1 z.2)
      (𝓝 (μ,μ)) (𝓝 μ) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have i (ρ : ProbabilityMeasure ℝ) : Integrable f (ρ : Measure ℝ) :=
    .of_bound f.continuous.aestronglyMeasurable _ (.of_forall f.norm_coe_le_norm)
  have e (ρ τ : ProbabilityMeasure ℝ) :
      (∫ z, f z ∂(half ρ τ : Measure ℝ)) = 1/2*(∫ z, f z ∂(ρ : Measure ℝ)) +
        1/2*(∫ z, f z ∂(τ : Measure ℝ)) := by
    change (∫ z, f z ∂(ENNReal.ofReal (1/2) • (ρ : Measure ℝ) +
      ENNReal.ofReal (1/2) • (τ : Measure ℝ))) = _
    rw [integral_add_measure ((i ρ).smul_measure ENNReal.ofReal_ne_top)
      ((i τ).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num)]
    rfl
  simp_rw [e]
  have l := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (continuous_fst.tendsto (μ,μ)) f
  have r := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (continuous_snd.tendsto (μ,μ)) f
  simpa only [show ∀ v : ℝ, 1/2*v+1/2*v=v from fun v => by ring] using
    (l.const_mul (1/2:ℝ)).add (r.const_mul (1/2:ℝ))

variable {μ ν κ : Measure ℝ≥0∞} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] {a : ℝ}

lemma midpoint_log (μ ν : Measure ℝ≥0∞) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    logLaw (mark (mid μ ν)) = half (logLaw (mark μ)) (logLaw (mark ν)) := by
  apply Subtype.ext
  change ((ENNReal.ofReal (1-1/2) • μ + ENNReal.ofReal (1/2) • ν).map ENNReal.toReal).map log = _
  rw [show (1:ℝ)-1/2=1/2 by norm_num,Measure.map_add _ _ ENNReal.measurable_toReal,
    Measure.map_smul _ ENNReal.measurable_toReal.aemeasurable,
    Measure.map_smul _ ENNReal.measurable_toReal.aemeasurable,Measure.map_add _ _ measurable_log,
    Measure.map_smul _ measurable_log.aemeasurable,Measure.map_smul _ measurable_log.aemeasurable]
  rfl

omit [IsProbabilityMeasure μ] in
lemma undo (h : Tame μ) : (μ.map lg).map (fun x => ENNReal.ofReal (exp x)) = μ := by
  rw [Measure.map_map (by fun_prop) lg_meas]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  filter_upwards [h.ne] with y l
  simp only [Function.comp_apply,lg,exp_log (ENNReal.toReal_pos l.1 l.2),
    ENNReal.ofReal_toReal l.2,id_eq]

lemma identify {n : ℕ} (h : Tame μ) (j : Tame ν) (e : input n μ = input n ν) : μ = ν := by
  have q := Weak.separate (map_moment h.int) (map_moment j.int)
    (by simp) e
  exact (undo h).symm.trans ((congrArg (fun m : Measure ℝ =>
    m.map (fun x => ENNReal.ofReal (exp x))) q).trans (undo j))

theorem isolated (F : Fixed a κ) :
    ∀ᶠ z in 𝓝 (a,logLaw (mark κ),logLaw (mark κ)),
      ∀ μ ν : Measure ℝ≥0∞, ∀ [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        logLaw (mark μ) = z.2.1 → logLaw (mark ν) = z.2.2 →
          Fixed z.1 μ → Fixed z.1 ν → μ = ν := by
  obtain ⟨C,p,t⟩ := nearby_dual F
  let l := logLaw (mark κ)
  have m := ((half_limit l).comp (continuous_snd.tendsto (a,l,l)))
  filter_upwards [((continuous_fst.tendsto (a,l,l)).prodMk_nhds m).eventually t]
    with z v μ ν _ _ i j h k
  have b : ∀ᵐ y ∂(mark (mid μ ν)).law, 0 < y :=
    (ae_map_iff ENNReal.measurable_toReal.aemeasurable measurableSet_Ioi).mpr
      ((between_tame h.tame k.tame (1/2)).ne.mono fun _ r => ENNReal.toReal_pos r.1 r.2)
  have q := log_comparison (p 0) h k (v _ b (by rw [midpoint_log,i,j]; rfl))
  simp only [sub_self,abs_zero,zero_div,mul_zero,norm_le_zero_iff,sub_eq_zero] at q
  exact identify h.tame k.tame q.symm

end SparseLaw.Slope.LogInsert.Cubic
