module

public import Mathlib.Probability.CDF
public import SparseLaw.Edge.Planar
public import SparseLaw.Flow.Continuous
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # Planar density from any inner cutoff, including zero -/

open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope
open PlanarEdge MatrixEdge

variable {d : ℝ≥0} {ν : Measure ℂ} [IsProbabilityMeasure ν]

private lemma radial_density (hd : 1 < (d:ℝ)) (hw : SpectralEdge.ModelEdge.Weak d ν)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (df : ∀ q ∈ Ioo r 1, HasDerivAt (radial d ν) (deriv (radial d ν) q) q)
    (pf : ∀ q ∈ Ioo r 1, 0 < deriv (radial d ν) q) :
    (ν.map (level d)).restrict (Ioi r) =
      (volume.restrict (Ioc r 1)).withDensity
        (fun q => ENNReal.ofReal (deriv (radial d ν) q)) := by
  have one := (AmplitudeEdge.model_smooth (MatrixEdge.model hd hw) hd).2.1
  have dp := zero_lt_one.trans hd

  refine Measure.ext_of_Iic _ _ fun q => ?_
  rw [Measure.restrict_apply measurableSet_Iic, inter_comm, Ioi_inter_Iic, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioc_inter_Iic, inf_comm]
  rcases le_total q r with hq | hq
  · rw [Ioc_eq_empty hq.not_gt, Ioc_eq_empty (min_le_of_left_le hq).not_gt]; simp
  have hb := le_min hq hr1
  have F (x : ℝ) : (ν.map (level d)).real (Iic x) = radial d ν x := by
    rw [radial_eq dp, map_measureReal_apply level_measurable measurableSet_Iic]
    rfl
  have e : radial d ν (min q 1) = radial d ν q := by
    rcases le_total q 1 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]; exact (one 1 le_rfl).trans (one q h).symm
  have c : ContinuousOn (radial d ν) (Icc r (min q 1)) := by
    intro x hx
    rcases hx.1.eq_or_lt with e | e
    · subst x
      have _ : IsProbabilityMeasure (ν.map (level d)) :=
        (Measure.isProbabilityMeasure_map_iff level_measurable.aemeasurable).2 inferInstance
      have eq : radial d ν = ⇑(ProbabilityTheory.cdf (ν.map (level d))) := by
        ext t
        rw [ProbabilityTheory.cdf_eq_real, F]
      rw [eq]
      exact ((ProbabilityTheory.cdf _).right_continuous r).mono Icc_subset_Ici_self
    · exact (Flow.radial_continuous hd hw (hr.trans_lt e)).continuousWithinAt
  have sub : Ioo r (min q 1) ⊆ Ioo r 1 :=
    Ioo_subset_Ioo le_rfl (min_le_right _ _)
  have D := fun x hx => df x (sub hx)
  have P := fun x hx => (pf x (sub hx)).le
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg c D P
  have hp : 0 ≤ᵐ[volume.restrict (Ioc r (min q 1))] deriv (radial d ν) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono P
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp, ← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb c D
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr hi),
    ← ofReal_measureReal, ← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.mpr hq) measurableSet_Iic,
    F, F, e]

/-- The normalized law above any nonnegative cutoff, including the unit circle. The
endpoint values of the derivative do not affect the density. The
assumption on the sign of the derivative gives integrability. -/
theorem planar_from (hd : 1 < (d:ℝ)) (hw : SpectralEdge.ModelEdge.Weak d ν)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (df : ∀ q ∈ Ioo r 1, HasDerivAt (radial d ν) (deriv (radial d ν) q) q)
    (pf : ∀ q ∈ Ioo r 1, 0 < deriv (radial d ν) q) :
    (normalized d ν).restrict {z | r < ‖z‖^2} =
      (volume.restrict {z : ℂ | r < ‖z‖^2 ∧ ‖z‖^2 ≤ 1}).withDensity
        (fun z => ENNReal.ofReal (deriv (radial d ν) (‖z‖^2) / Real.pi)) := by
  have rot : Invariant ν :=
    invariant_of_open (SpectralEdge.Manuscript.rotation hd hw (SpectralEdge.Plant.small_log hd))
  have ms : Measurable fun z : ℂ => z / (√(d:ℝ) : ℝ) := by fun_prop
  have fin : IsFiniteMeasure (normalized d ν) := Measure.isFiniteMeasure_map ν _
  have rot' : Invariant (normalized d ν) := fun u => by
    refine ⟨by fun_prop, ?_⟩
    rw [normalized, Measure.map_map (by fun_prop) ms]
    conv_rhs => rw [← (rot u).map_eq, Measure.map_map ms (rot u).measurable]
    congr 1; ext z; exact (mul_div_assoc _ _ _).symm
  have im : (normalized d ν).map (level 1) = ν.map (level d) := by
    rw [normalized, Measure.map_map level_measurable ms]
    congr 1; ext z
    simp [level, div_pow, Real.sq_sqrt d.coe_nonneg]
  have H := radial_density hd hw hr hr1 df pf
  rw [← im] at H
  simpa [level] using planar_of_radial one_pos rot' hr (measurable_deriv _) H

/-- The normalized law outside squared radius 1/d, including the unit circle. The
endpoint values of the derivative do not affect the density. The
assumption on the sign of the derivative gives integrability. -/
theorem planar (hd : 1 < (d:ℝ)) (hw : SpectralEdge.ModelEdge.Weak d ν)
    (df : ∀ q ∈ Ioo (1/(d:ℝ)) 1, HasDerivAt (radial d ν) (deriv (radial d ν) q) q)
    (pf : ∀ q ∈ Ioo (1/(d:ℝ)) 1, 0 < deriv (radial d ν) q) :
    (normalized d ν).restrict {z | 1/(d:ℝ) < ‖z‖^2} =
      (volume.restrict {z : ℂ | 1/(d:ℝ) < ‖z‖^2 ∧ ‖z‖^2 ≤ 1}).withDensity
        (fun z => ENNReal.ofReal (deriv (radial d ν) (‖z‖^2) / Real.pi)) := by
  exact planar_from hd hw (by positivity) ((div_lt_one (zero_lt_one.trans hd)).mpr hd).le df pf

/-- The density with the atom, conditional on interior
differentiability and positivity. No differentiability or atomlessness
at the origin is required. -/
theorem planar_with_atom (hd : 1 < (d:ℝ)) (hw : SpectralEdge.ModelEdge.Weak d ν)
    (df : ∀ q ∈ Ioo (0:ℝ) 1, HasDerivAt (radial d ν) (deriv (radial d ν) q) q)
    (pf : ∀ q ∈ Ioo (0:ℝ) 1, 0 < deriv (radial d ν) q) :
    normalized d ν = ENNReal.ofReal (radial d ν 0) • Measure.dirac (0:ℂ) +
      (volume.restrict {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}).withDensity
        (fun z => ENNReal.ofReal (deriv (radial d ν) (‖z‖^2) / Real.pi)) := by
  have H := planar_from hd hw le_rfl zero_le_one df pf
  have dp := zero_lt_one.trans hd
  have atom : ENNReal.ofReal (radial d ν 0) = normalized d ν {0} := by
    rw [radial_eq dp, ofReal_measureReal, normalized, Measure.map_apply (by fun_prop)
      (measurableSet_singleton _)]
    congr 1
    ext z
    have nd : (↑(√(d:ℝ)) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr dp).ne'
    simp [div_le_iff₀ dp, div_eq_zero_iff, nd, sq_nonpos_iff]
  have off : {z : ℂ | 0 < ‖z‖^2} = ({0} : Set ℂ)ᶜ := by
    ext z; simp [sq_pos_iff]
  have boundary : {z : ℂ | 0 < ‖z‖^2 ∧ ‖z‖^2 ≤ 1} =ᵐ[volume]
      {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (Measure.addHaar_sphere volume (0:ℂ) 1)] with z hz
    rw [mem_sphere_zero_iff_norm] at hz
    simp only [sq_pos_iff, norm_ne_zero_iff, norm_pos_iff]
    have v := norm_nonneg z
    exact and_congr_right fun _ => ⟨fun h => lt_of_le_of_ne (by nlinarith) hz,
      fun h => by nlinarith⟩
  rw [off, Measure.restrict_congr_set boundary] at H
  rw [atom, ← H, ← Measure.restrict_singleton, Measure.restrict_add_restrict_compl
    (measurableSet_singleton _)]

end SparseLaw.Slope
