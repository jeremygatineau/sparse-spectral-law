module

public import ManuscriptRotation
public import SparseLaw.Edge.Matrix
public import SparseLaw.Edge.RadialMeasure
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # The planar density at the edge

Every weak limit ν of the spectra of the Bernoulli(d/n) matrices is invariant under rotations, by Coste and
Zhu, and near the edge its radial distribution function F is C¹ with a positive derivative f, by
`AmplitudeEdge.spectral_density`. As F = 1 beyond the edge, `planar_of_radial` gives on {1-ρ < |z|²/d} exactly
the planar density f(|z|²/d)/(πd), supported on |z|²/d ≤ 1 (`planar_density`). In particular there is no atom,
no singular part and no mass beyond the edge. The interior and the atom at 0 are not addressed.

For every k the density is Cᵏ up to the edge, on a neighbourhood that depends on k (`planar_smooth`), and its
expansion there has the edge coefficients (`planar_expansion`). Each statement is given in the units of the
adjacency matrix and, with d replaced by 1 in the level, for the matrix divided by √d. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Nat
noncomputable section
namespace SparseLaw.PlanarEdge
open Stationary (edgeCoefficient)

variable {d : ℝ≥0} {ν : Measure ℂ} [IsProbabilityMeasure ν]

/-- The normalized limit, for the matrix divided by √d. -/
def normalized (d : ℝ≥0) (ν : Measure ℂ) : Measure ℂ := ν.map fun z => z / (√(d:ℝ) : ℝ)

/-- Near the edge the image of ν under the level has a continuous positive density, the derivative of the
radial distribution function, and no mass beyond 1. -/
lemma radial_data (hd : 1 < (d:ℝ)) (hw : SpectralEdge.ModelEdge.Weak d ν) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ f : ℝ → ℝ, Continuous f ∧ (∀ q, 0 < f q) ∧ f 1 = 1 - 1/(d:ℝ) ∧
      (∀ q ∈ Icc (1-ρ) 1, HasDerivWithinAt (MatrixEdge.radial d ν) (f q) (Icc (1-ρ) 1) q) ∧
      (ν.map (level d)).restrict (Ioi (1-ρ)) =
        (volume.restrict (Ioc (1-ρ) 1)).withDensity fun q => ENNReal.ofReal (f q) := by
  obtain ⟨-, ρ, rp, f, cf, pf, f1, df, inc⟩ := AmplitudeEdge.spectral_density hd hw
  have one := (AmplitudeEdge.model_smooth (MatrixEdge.model hd hw) hd).2.1
  let r := min ρ (1/2)
  have r0 : 0 < r := lt_min rp (by norm_num)
  have r2 : r ≤ 1/2 := min_le_right _ _
  have le : 1 - r ≤ 1 := by linarith
  have sub : Icc (1-r) 1 ⊆ Icc (1-ρ) 1 := Icc_subset_Icc (by linarith [min_le_left ρ (1/2)]) le_rfl
  let g : ℝ → ℝ := IccExtend le fun x => f x
  have cg : Continuous g := Continuous.Icc_extend' (cf.mono sub).domRestrict
  have pg (q) : 0 < g q := pf _ (sub (projIcc _ _ le q).2)
  have eg : ∀ q ∈ Icc (1-r) 1, g q = f q := fun q hq => IccExtend_of_mem le _ hq
  refine ⟨r, r0, by linarith, g, cg, pg, by rw [eg 1 (right_mem_Icc.mpr le), f1], fun q hq => ?_, ?_⟩
  · rw [eg q hq]
    exact (df q (sub hq)).mono sub
  refine Measure.ext_of_Iic _ _ fun q => ?_
  rw [Measure.restrict_apply measurableSet_Iic, inter_comm, Ioi_inter_Iic, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioc_inter_Iic, inf_comm]
  rcases le_total q (1-r) with hq | hq
  · rw [Ioc_eq_empty hq.not_gt, Ioc_eq_empty (min_le_of_left_le hq).not_gt]; simp
  have hb : min q 1 ∈ Icc (1-r) 1 := ⟨le_min hq le, min_le_right _ _⟩
  have F (x : ℝ) : (ν.map (level d)).real (Iic x) = MatrixEdge.radial d ν x := by
    rw [MatrixEdge.radial_eq (zero_lt_one.trans hd), map_measureReal_apply level_measurable measurableSet_Iic]
    rfl
  have e : MatrixEdge.radial d ν (min q 1) = MatrixEdge.radial d ν q := by
    rcases le_total q 1 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]; exact (one 1 le_rfl).trans (one q h).symm
  rw [← ofReal_integral_eq_lintegral_ofReal (cg.intervalIntegrable (1-r) (min q 1)).1
      (.of_forall fun q => (pg q).le), ← intervalIntegral.integral_of_le hb.1, ← ofReal_measureReal, ← Iic_sdiff_Iic,
    measureReal_sdiff (Iic_subset_Iic.mpr hq) measurableSet_Iic, F, F, ← e,
    inc _ (sub (left_mem_Icc.mpr le)) _ (sub hb) hb.1]
  refine congrArg _ (intervalIntegral.integral_congr fun x hx => ?_)
  rw [uIcc_of_le hb.1] at hx
  exact (eg x ⟨hx.1, hx.2.trans hb.2⟩).symm

/-- **Planar density at the edge.** The same ρ and f serve the units of the adjacency matrix and the normalized
units. Both left sides are over the full region outside the inner circle, so the identities exclude atoms,
mass on circles, any singular part there and mass beyond the edge. -/
theorem planar_density (hd : 1 < (d:ℝ)) (hw : SpectralEdge.ModelEdge.Weak d ν) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ f : ℝ → ℝ, Continuous f ∧ (∀ q, 0 < f q) ∧ f 1 = 1 - 1/(d:ℝ) ∧
      (∀ q ∈ Icc (1-ρ) 1,
        HasDerivWithinAt (MatrixEdge.radial d ν) (f q) (Icc (1-ρ) 1) q) ∧
      ν.restrict {z | 1-ρ < ‖z‖ ^ 2 / d} =
        (volume.restrict {z : ℂ | 1-ρ < ‖z‖ ^ 2 / d ∧ ‖z‖ ^ 2 / d ≤ 1}).withDensity
          (fun z => ENNReal.ofReal (f (‖z‖ ^ 2 / d) / (Real.pi * d))) ∧
      (normalized d ν).restrict {w | 1-ρ < ‖w‖ ^ 2} =
        (volume.restrict {w : ℂ | 1-ρ < ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ 1}).withDensity
          (fun w => ENNReal.ofReal (f (‖w‖ ^ 2) / Real.pi)) := by
  obtain ⟨ρ, r0, r1, f, cf, pf, f1, df, H⟩ := radial_data hd hw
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
  have B := planar_of_radial one_pos rot' (by linarith) cf.measurable (r := 1-ρ) (by rwa [im])
  exact ⟨ρ, r0, r1, f, cf, pf, f1, df,
    planar_of_radial (zero_lt_one.trans hd) rot (by linarith) cf.measurable H, by simpa [level] using B⟩

/-- There is no mass outside the closed disk of radius √d. -/
theorem no_outside (hd : 1 < (d:ℝ)) (hw : SpectralEdge.ModelEdge.Weak d ν) :
    ν {z : ℂ | 1 < ‖z‖ ^ 2 / d} = 0 := by
  have h := (AmplitudeEdge.model_smooth (MatrixEdge.model hd hw) hd).2.1 1 le_rfl
  change MatrixEdge.radial d ν 1 = 1 at h
  rw [MatrixEdge.radial_eq (zero_lt_one.trans hd), measureReal_def, ENNReal.toReal_eq_one_iff,
    ← prob_compl_eq_zero_iff (measurableSet_le (by fun_prop) measurable_const)] at h
  simpa only [compl_ofPred, not_le] using h

omit [IsProbabilityMeasure ν] in
/-- The density tends to (d-1)/(πd²) in raw units and (1-1/d)/π in normalized units. -/
theorem edge_value (hd : 1 < (d:ℝ)) {f : ℝ → ℝ} (cf : Continuous f) (f1 : f 1 = 1 - 1/(d:ℝ)) :
    Tendsto (fun z : ℂ => f (‖z‖ ^ 2 / d) / (Real.pi * d))
      (comap (fun z : ℂ => ‖z‖ ^ 2 / d) (𝓝[<] 1)) (𝓝 (((d:ℝ) - 1) / (Real.pi * d ^ 2))) ∧
    Tendsto (fun w : ℂ => f (‖w‖ ^ 2) / Real.pi)
      (comap (fun w : ℂ => ‖w‖ ^ 2) (𝓝[<] 1)) (𝓝 ((1 - 1/(d:ℝ)) / Real.pi)) := by
  have hp : (d:ℝ) ≠ 0 := (zero_lt_one.trans hd).ne'
  have t : Tendsto f (𝓝[<] 1) (𝓝 (1 - 1/(d:ℝ))) := f1 ▸ cf.continuousAt.mono_left inf_le_left
  rw [show ((d:ℝ) - 1) / (Real.pi * d ^ 2) = (1 - 1/(d:ℝ)) / (Real.pi * d) by field_simp]
  exact ⟨(t.comp tendsto_comap).div_const _, (t.comp tendsto_comap).div_const _⟩

/-! ### Smoothness and expansion -/

variable {ρ : ℝ} {f : ℝ → ℝ} (hd : 1 < (d:ℝ)) (hw : SpectralEdge.ModelEdge.Weak d ν) (r0 : 0 < ρ)
  (df : ∀ q ∈ Icc (1-ρ) 1,
    HasDerivWithinAt (MatrixEdge.radial d ν) (f q) (Icc (1-ρ) 1) q) (k : ℕ)
include hd hw r0 df

private lemma density_smooth : ∃ t > 0, t ≤ ρ ∧ ContDiffOn ℝ k f (Icc (1-t) 1) := by
  obtain ⟨s, s0, c⟩ := (AmplitudeEdge.spectral_density hd hw).1 (k+1)
  have t0 : 0 < min s ρ := lt_min s0 r0
  have u := uniqueDiffOn_Icc (sub_lt_self 1 t0)
  refine ⟨min s ρ, t0, min_le_right _ _, ?_⟩
  refine ((c.mono (Icc_subset_Icc (sub_le_sub_left (min_le_left _ _) 1) le_rfl)).derivWithin u (m := k)
    (by norm_cast)).congr fun q hq => ?_
  have sub : Icc (1 - min s ρ) 1 ⊆ Icc (1-ρ) 1 := Icc_subset_Icc (sub_le_sub_left (min_le_right _ _) 1) le_rfl
  exact (((df q (sub hq)).mono sub).derivWithin (u q hq)).symm

/-- The planar density is Cᵏ on the half-open annulus, including the outer circle. -/
theorem planar_smooth :
    ∃ t > 0, t ≤ ρ ∧ ContDiffOn ℝ k (fun z : ℂ => f (‖z‖ ^ 2 / d) / (Real.pi * d))
      {z | 1-t < ‖z‖ ^ 2 / d ∧ ‖z‖ ^ 2 / d ≤ 1} := by
  obtain ⟨t, t0, tr, c⟩ := density_smooth hd hw r0 df k
  refine ⟨t, t0, tr, .div_const (c.comp ((contDiff_norm_sq ℝ).div_const _).contDiffOn ?_) _⟩
  exact fun z hz => ⟨hz.1.le, hz.2⟩

/-- The Cᵏ statement for the density of the normalized law. -/
theorem planar_smooth_unit :
    ∃ t > 0, t ≤ ρ ∧ ContDiffOn ℝ k (fun w : ℂ => f (‖w‖ ^ 2) / Real.pi)
      {w | 1-t < ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ 1} := by
  obtain ⟨t, t0, tr, c⟩ := density_smooth hd hw r0 df k
  refine ⟨t, t0, tr, .div_const (c.comp (contDiff_norm_sq ℝ).contDiffOn ?_) _⟩
  exact fun w hw => ⟨hw.1.le, hw.2⟩

omit hd hw r0 df in
private lemma iterated_Icc {t : ℝ} (t0 : 0 < t) (n : ℕ) (g : ℝ → ℝ) :
    iteratedDerivWithin n g (Icc 0 t) 0 = iteratedDerivWithin n g (Ici 0) 0 := by
  unfold iteratedDerivWithin
  rw [iteratedFDerivWithin_congr_set]
  rw [← nhdsWithin_eq_iff_eventuallyEqSet, nhdsWithin_Icc_eq_nhdsGE t0]

/-- The one-sided derivatives of the radial density in h = 1 - q are those of the derivative of the tail
1 - F(1-h), so they are given by the edge coefficients. -/
theorem density_coefficients (n : ℕ) :
    iteratedDerivWithin n (fun h => f (1-h)) (Ici 0) 0 = (n+1)! * edgeCoefficient d (n+1) := by
  obtain ⟨T, e, dT⟩ := (AmplitudeEdge.model_smooth (MatrixEdge.model hd hw) hd).2.2
  obtain ⟨s, s0, hs⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp e
  let t := min s ρ
  have t0 : 0 < t := lt_min s0 r0
  have m : MapsTo (fun x : ℝ => 1 - x) (Icc 0 t) (Icc (1-ρ) 1) := fun x hx =>
    ⟨by linarith [hx.2.trans (min_le_right s ρ)], by linarith [hx.1]⟩
  have eT : EqOn (fun h => 1 - MatrixEdge.radial d ν (1-h)) T (Icc 0 t) := fun h hh => by
    linarith [show MatrixEdge.radial d ν (1-h) = 1 - T h from hs ⟨hh.1, hh.2.trans (min_le_left _ _)⟩]
  have D : EqOn (derivWithin T (Icc 0 t)) (fun h => f (1-h)) (Icc 0 t) := fun h hh => by
    have a := ((df (1-h) (m hh)).comp h ((hasDerivAt_id h).const_sub 1).hasDerivWithinAt m).const_sub 1
    rw [mul_neg_one, neg_neg] at a
    exact (a.congr (fun x hx => (eT hx).symm) (eT hh).symm).derivWithin (uniqueDiffOn_Icc t0 h hh)
  rw [← dT (n+1), ← iterated_Icc t0, ← iterated_Icc t0,
    ← iteratedDerivWithin_congr D (left_mem_Icc.mpr t0.le), ← iteratedDerivWithin_succ']

/-- The expansion of the radial density, with an O(hᵏ) error at every order. -/
private lemma density_expansion {c : ℝ} (hc : 0 < c) : ∃ t > 0, t ≤ ρ ∧ ∃ C : ℝ, ∀ q ∈ Icc (1-t) 1,
    |f q / c - (∑ n ∈ Finset.range k, (n+1) * edgeCoefficient d (n+1) * (1-q) ^ n) / c| ≤ C * (1-q) ^ k := by
  obtain ⟨t, t0, tr, cf⟩ := density_smooth hd hw r0 df k
  have cg : ContDiffOn ℝ k (fun h => f (1-h)) (Icc 0 t) :=
    cf.comp (contDiff_const.sub contDiff_id).contDiffOn fun x hx =>
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
  suffices H : ∃ C : ℝ, ∀ h ∈ Icc 0 t, |f (1-h) - ∑ n ∈ Finset.range k,
      (n+1) * edgeCoefficient d (n+1) * h ^ n| ≤ C * h ^ k by
    obtain ⟨C, hC⟩ := H
    refine ⟨t, t0, tr, C / c, fun q hq => ?_⟩
    have := hC (1-q) ⟨by linarith [hq.2], by linarith [hq.1]⟩
    rw [sub_sub_cancel] at this
    rw [← sub_div, abs_div, abs_of_pos hc, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right this hc.le
  cases k with
  | zero =>
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn cg.continuousOn
    exact ⟨C, fun h hh => by simpa using hC h hh⟩
  | succ n =>
    obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := n) (by exact_mod_cast cg)
    refine ⟨C, fun h hh => ?_⟩
    have b := hC h hh
    rw [taylor_within_apply, sub_zero, Real.norm_eq_abs] at b
    convert b using 3
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iterated_Icc t0, density_coefficients hd hw r0 df, smul_eq_mul, Nat.factorial_succ]
    push_cast
    field_simp

/-- The one-sided expansion of the planar density, with an O(hᵏ) error at every order. -/
theorem planar_expansion :
    ∃ t > 0, t ≤ ρ ∧ ∃ C : ℝ, ∀ z : ℂ, 1-t ≤ ‖z‖ ^ 2 / d → ‖z‖ ^ 2 / d ≤ 1 →
      |f (‖z‖ ^ 2 / d) / (Real.pi * d) - (∑ n ∈ Finset.range k,
        (n+1) * edgeCoefficient d (n+1) * (1 - ‖z‖ ^ 2 / d) ^ n) / (Real.pi * d)| ≤
          C * (1 - ‖z‖ ^ 2 / d) ^ k := by
  obtain ⟨t, t0, tr, C, H⟩ :=
    density_expansion hd hw r0 df k (mul_pos Real.pi_pos (zero_lt_one.trans hd))
  exact ⟨t, t0, tr, C, fun z h1 h2 => H _ ⟨h1, h2⟩⟩

/-- The expansion for the density of the normalized law. -/
theorem planar_expansion_unit :
    ∃ t > 0, t ≤ ρ ∧ ∃ C : ℝ, ∀ w : ℂ, 1-t ≤ ‖w‖ ^ 2 → ‖w‖ ^ 2 ≤ 1 →
      |f (‖w‖ ^ 2) / Real.pi - (∑ n ∈ Finset.range k,
        (n+1) * edgeCoefficient d (n+1) * (1 - ‖w‖ ^ 2) ^ n) / Real.pi| ≤
          C * (1 - ‖w‖ ^ 2) ^ k := by
  obtain ⟨t, t0, tr, C, H⟩ := density_expansion hd hw r0 df k Real.pi_pos
  exact ⟨t, t0, tr, C, fun w h1 h2 => H _ ⟨h1, h2⟩⟩

end SparseLaw.PlanarEdge
