module

public import LocalRadial
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # Rotation-invariant measures on the plane

A rotation-invariant measure on ℂ is determined by its image under the level s(z) = |z|²/d. To see this,
average over the unit circle with its Haar probability: the integral of k(s(z)) over a set S is the integral of
k(q) α(S, q) against the image measure, where α(S, q) is the fraction of the circle of level q that lies in S
(`Invariant.lintegral`). Area is invariant, and its image is πd times length (`area_image`).

So if the image has density f on (r, 1] and no mass beyond 1, then the measure itself has planar density
f(s(z))/(πd) on the corresponding annulus: `planar_of_radial`. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.PlanarEdge

/-- Normalized squared radius. -/
def level (d : ℝ) (z : ℂ) : ℝ := ‖z‖ ^ 2 / d

/-- Invariance under all rotations about the origin. -/
def Invariant (m : Measure ℂ) : Prop := ∀ u : Circle, MeasurePreserving (fun z : ℂ => u * z) m m

variable {d r : ℝ} {m ν : Measure ℂ}

/-- The level is measurable. -/
lemma level_measurable : Measurable (level d) := by unfold level; fun_prop

/-- The radius of the circle of level s(z) is |z|. -/
lemma sqrt_level (hd : 0 < d) (z : ℂ) : √(d * level d z) = ‖z‖ := by
  rw [level, mul_div_cancel₀ _ hd.ne', Real.sqrt_sq (norm_nonneg z)]

/-- Rotation invariance on open sets extends to all Borel sets. -/
lemma invariant_of_open [IsFiniteMeasure ν] (h : SpectralEdge.Radial.rotational ν) : Invariant ν := by
  intro u
  have hu : Measurable fun z : ℂ => u * z := by fun_prop
  exact ⟨hu, Measure.OuterRegular.ext_isOpen fun S hS => by
    rw [Measure.map_apply hu hS.measurableSet, h u u.norm_coe S hS]⟩

/-- Haar probability on the circle. -/
private def angle : Measure Circle := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)

private instance : Measure.IsMulLeftInvariant angle := by unfold angle; infer_instance

private instance : IsProbabilityMeasure angle :=
  ⟨by simpa [angle] using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Circle))⟩

/-- The fraction of the circle of level q that lies in S. -/
private def arc (d : ℝ) (S : Set ℂ) (q : ℝ) : ℝ≥0∞ := angle {u | (u:ℂ) * (√(d * q) : ℝ) ∈ S}

private lemma arc_measurable {S : Set ℂ} (hS : MeasurableSet S) : Measurable (arc d S) :=
  measurable_measure_prodMk_left (s := {p : ℝ × Circle | (p.2:ℂ) * (√(d * p.1) : ℝ) ∈ S})
    ((by fun_prop : Measurable fun p : ℝ × Circle => (p.2:ℂ) * (√(d * p.1) : ℝ)) hS)

/-- Integrals against an invariant measure depend only on its image under the level. -/
private lemma Invariant.lintegral [SFinite m] (h : Invariant m) (hd : 0 < d) {S : Set ℂ} (hS : MeasurableSet S)
    {J : Set ℝ} (hJ : MeasurableSet J) {k : ℝ → ℝ≥0∞} (hk : Measurable k) :
    ∫⁻ z in S ∩ level d ⁻¹' J, k (level d z) ∂m = ∫⁻ q in J, k q * arc d S q ∂m.map (level d) := by
  have hT : MeasurableSet (level d ⁻¹' J) := level_measurable hJ
  set g : ℂ → ℝ≥0∞ := (S ∩ level d ⁻¹' J).indicator fun z => k (level d z)
  have hg : Measurable g := (hk.comp level_measurable).indicator (hS.inter hT)
  have point (z : ℂ) : ∫⁻ u : Circle, g (u * z) ∂angle =
      (level d ⁻¹' J).indicator (fun z => k (level d z) * arc d S (level d z)) z := by
    obtain ⟨v, hv, e⟩ := SpectralEdge.Radial.direction z
    let w : Circle := ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩
    have a : arc d S (level d z) = angle {u | (u:ℂ) * z ∈ S} := by
      rw [arc, sqrt_level hd, ← measure_preimage_mul angle w]
      congr 1; ext u
      have : ((w * u : Circle) : ℂ) * (‖z‖ : ℝ) = u * z := by
        conv_rhs => rw [e]
        rw [Circle.coe_mul]; ring
      simp only [mem_preimage, mem_ofPred_eq, this]
    have s (u : Circle) : level d (u * z) = level d z := by simp [level]
    have mS : MeasurableSet {u : Circle | (u:ℂ) * z ∈ S} :=
      (by fun_prop : Measurable fun u : Circle => (u:ℂ) * z) hS
    by_cases hz : level d z ∈ J
    · have e (u : Circle) : g (u * z) = k (level d z) * {u : Circle | (u:ℂ) * z ∈ S}.indicator 1 u := by
        by_cases hu : (u:ℂ) * z ∈ S <;> simp [g, indicator, s, hz, hu]
      rw [lintegral_congr e, lintegral_const_mul _ (measurable_one.indicator mS), lintegral_indicator_one mS,
        ← a, indicator_of_mem (show z ∈ level d ⁻¹' J from hz)]
    · rw [indicator_of_notMem (show z ∉ level d ⁻¹' J from hz)]
      simp [g, s, hz]
  have mk := hk.mul (arc_measurable (d := d) hS)
  rw [show ∫⁻ q in J, k q * arc d S q ∂m.map (level d) = _ from setLIntegral_map hJ mk level_measurable,
    ← lintegral_indicator hT, ← lintegral_indicator (hS.inter hT)]
  refine Eq.trans ?_ ((lintegral_lintegral_swap (f := fun z (u : Circle) => g (u * z))
    (hg.comp (by fun_prop)).aemeasurable).symm.trans (lintegral_congr point))
  simp only [(h _).lintegral_comp hg, lintegral_const, measure_univ, mul_one, g]

/-- The image of the area under the level is πd times length. -/
lemma area_image (hd : 0 < d) :
    volume.map (level d) = ENNReal.ofReal (Real.pi * d) • volume.restrict (Ioi 0) := by
  have c0 : 0 ≤ Real.pi * d := by positivity
  have disk (q : ℝ) : volume (level d ⁻¹' Iic q) = ENNReal.ofReal (Real.pi * d) * ENNReal.ofReal q := by
    rcases le_or_gt 0 q with hq | hq
    · have e : level d ⁻¹' Iic q = Metric.closedBall (0:ℂ) (√(d * q)) := by
        ext z
        rw [mem_preimage, mem_Iic, Metric.mem_closedBall, dist_zero_right,
          Real.le_sqrt (norm_nonneg z) (mul_nonneg hd.le hq), level, div_le_iff₀ hd, mul_comm]
      rw [e, Complex.volume_closedBall, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (mul_nonneg hd.le hq), ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
        ← ENNReal.ofReal_mul (mul_nonneg hd.le hq), ← ENNReal.ofReal_mul c0]
      congr 1; ring
    · have e : level d ⁻¹' Iic q = ∅ := by
        ext z
        simpa [level] using hq.trans_le (by positivity)
      rw [e, measure_empty, ENNReal.ofReal_of_nonpos hq.le, mul_zero]
  refine Measure.ext_of_Ioc' _ _ (fun a b _ => ?_) fun a b h => ?_
  · refine ne_top_of_le_ne_top ?_ (measure_mono Ioc_subset_Iic_self)
    rw [Measure.map_apply level_measurable measurableSet_Iic, disk]; finiteness
  have sub := preimage_mono (f := level d) (Iic_subset_Iic.mpr h.le)
  rw [Measure.map_apply level_measurable measurableSet_Ioc, ← Iic_sdiff_Iic, preimage_sdiff,
    measure_sdiff sub (level_measurable measurableSet_Iic).nullMeasurableSet (by rw [disk]; finiteness),
    disk, disk, ← ENNReal.mul_sub (by finiteness), smul_apply, smul_eq_mul,
    Iic_sdiff_Iic, Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioi, Real.volume_Ioc,
    ENNReal.ofReal_sub _ (le_max_right _ _)]
  congr 2
  rcases le_total 0 a with ha | ha <;> simp [ha]

/-- The planar density of an invariant measure whose image under the level has density f on (r, 1] and no
mass beyond 1. -/
theorem planar_of_radial [IsFiniteMeasure ν] (hd : 0 < d) (h : Invariant ν) (h0 : 0 ≤ r) {f : ℝ → ℝ}
    (hf : Measurable f) (H : (ν.map (level d)).restrict (Ioi r) =
      (volume.restrict (Ioc r 1)).withDensity fun q => ENNReal.ofReal (f q)) :
    ν.restrict {z | r < level d z} = (volume.restrict {z | r < level d z ∧ level d z ≤ 1}).withDensity
      fun z => ENNReal.ofReal (f (level d z) / (Real.pi * d)) := by
  have c0 : 0 < Real.pi * d := by positivity
  have hg : Measurable fun q => ENNReal.ofReal (f q / (Real.pi * d)) := by fun_prop
  have vol : Invariant volume := fun u => SpectralEdge.LocalRadial.rotation u.norm_coe
  ext S hS
  have A := h.lintegral hd hS (measurableSet_Ioi (a := r)) measurable_one
  have B := vol.lintegral hd hS (measurableSet_Ioc (a := r) (b := 1)) hg
  simp only [Pi.one_apply, setLIntegral_one, one_mul] at A
  rw [Measure.restrict_apply hS, withDensity_apply _ hS, Measure.restrict_restrict hS]
  refine A.trans (Eq.trans ?_ B.symm)
  rw [H, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (arc_measurable hS), area_image hd,
    Measure.restrict_smul, lintegral_smul_measure, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr fun x (hx : x ∈ Ioc r 1) => h0.trans_lt hx.1, smul_eq_mul]
  refine Eq.trans ?_ (lintegral_const_mul _ (hg.mul (arc_measurable hS)))
  refine lintegral_congr fun q => ?_
  rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul c0.le, mul_div_cancel₀ _ c0.ne']

end SparseLaw.PlanarEdge
