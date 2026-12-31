module

public import SparseLaw.Slope.SlopeExtension

@[expose] public section


/-! # The first derivative on the whole positive window

At x > 0 take the product of the right neighbourhood of degree one
and a neighbourhood of x. Both the interior derivatives and their
continuous boundary extension tend to the same value on this filter.
Thus one can differentiate the limiting profile.
-/
open MeasureTheory Set Filter Topology Real
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly
open SpectralEdge Slope.Survival

lemma inside_product {x : ℝ} (p : 0 < x) :
    Tendsto id ((𝓝[>] (1:ℝ)) ×ˢ 𝓝 x) (𝓝[openWindow] (1,x)) := by
  have m : Tendsto id ((𝓝[>] (1:ℝ)) ×ˢ 𝓝 x) (𝓝 (1,x)) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mono nhdsWithin_le_nhds le_rfl
  have l : Tendsto (fun z : ℝ × ℝ => (z.1-1)*z.2) ((𝓝[>] (1:ℝ)) ×ˢ 𝓝 x) (𝓝 0) := by
    simpa using (m.fst_nhds.sub_const 1).mul m.snd_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨m,?_⟩
  filter_upwards [tendsto_fst.eventually (self_mem_nhdsWithin (s := Ioi (1:ℝ))),
    m.snd_nhds.eventually (lt_mem_nhds p),l.eventually (gt_mem_nhds one_pos)]
    with z h j k using ⟨h,j,k⟩

lemma in_positive {z : ℝ × ℝ} (m : z ∈ openWindow) : z ∈ interiorWindow :=
  ⟨m.1.le,m.2⟩

lemma in_window {z : ℝ × ℝ} (m : z ∈ interiorWindow) : z ∈ RadialTaylor.window :=
  ⟨m.1,m.2.1.le,m.2.2⟩

variable {μ : ℝ≥0 → Measure ℂ} [∀ d, IsProbabilityMeasure (μ d)]
  (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d))
include hμ

lemma face_deriv {x : ℝ} (p : 0 < x) :
    HasDerivAt (fun y => radialWindow μ (1,y)) (extendedSlope μ (1,x)) x := by
  have i := inside_product p
  have t := tendsto_nhdsWithin_iff.mp i
  have j : Tendsto id ((𝓝[>] (1:ℝ)) ×ˢ 𝓝 x) (𝓝[interiorWindow] (1,x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨t.1,t.2.mono fun _ h => in_positive h⟩
  have v : Tendsto (fun z : ℝ × ℝ => ((1:ℝ),z.2))
      ((𝓝[>] (1:ℝ)) ×ˢ 𝓝 x) (𝓝[interiorWindow] (1,x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds t.1.snd_nhds,
      t.2.mono fun _ h => ⟨le_rfl,h.2.1,by simp⟩⟩
  have c : ContinuousWithinAt (extendedSlope μ) interiorWindow (1,x) :=
    extended_cont hμ _ ⟨le_rfl,p,by simp⟩
  refine hasDerivAt_of_tendstoUniformlyOnFilter
    (f := fun d y => radialWindow μ (d,y)) (f' := fun d y => extendedSlope μ (d,y))
    (g' := fun y => extendedSlope μ (1,y)) (l := 𝓝[>] (1:ℝ)) ?_ ?_ ?_
  · exact tendstoUniformlyOnFilter_iff_tendsto.mpr
      (((c.tendsto.comp v).prodMk_nhds (c.tendsto.comp j)).mono_right (nhds_le_uniformity _))
  · filter_upwards [t.2] with z h
    exact (first_deriv hμ h).congr_deriv (extended_inside hμ h).symm
  · filter_upwards [lt_mem_nhds p] with y h
    have l := tendsto_nhdsWithin_iff.mp (vertical_inside h)
    have a : Tendsto (fun d : ℝ => (d,y)) (𝓝[>] 1) (𝓝[RadialTaylor.window] (1,y)) :=
      tendsto_nhdsWithin_iff.mpr ⟨l.1,l.2.mono fun _ m => in_window (in_positive m)⟩
    exact (window_value hμ (1,y) ⟨le_rfl,h.le,by simp⟩).tendsto.comp a

theorem profile_derivative {x : ℝ} (p : 0 < x) :
    HasDerivAt G (-(2*Critical.average p)) x := by
  simpa only [radialWindow,↓reduceIte,extended_at_one hμ p] using face_deriv hμ p

lemma positive_deriv {z : ℝ × ℝ} (h : z ∈ interiorWindow) :
    HasDerivAt (fun y => radialWindow μ (z.1,y)) (extendedSlope μ z) z.2 := by
  obtain ⟨d,x⟩ := z
  rcases (show 1 ≤ d from h.1).eq_or_lt with rfl|j
  · exact face_deriv hμ h.2.1
  have m : (d,x) ∈ openWindow := ⟨j,h.2⟩
  exact (first_deriv hμ m).congr_deriv (extended_inside hμ m).symm

theorem positive_window_derivative :
    ContinuousOn (firstSlope μ) interiorWindow ∧ ∀ z ∈ interiorWindow, 0 < firstSlope μ z := by
  have e : EqOn (firstSlope μ) (extendedSlope μ) interiorWindow := fun z h =>
    (positive_deriv hμ h).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ h.2.1.le)
  refine ⟨(extended_cont hμ).congr e,fun z h => ?_⟩
  obtain ⟨c,p,t⟩ := positive_secants hμ z (in_window h) h.2.1
  rw [e h]
  refine p.trans_le (ge_of_tendsto ((positive_deriv hμ h).tendsto_slope.mono_left
    (nhdsGT_le_nhdsNE z.2)) ?_)
  filter_upwards [t,self_mem_nhdsWithin] with y hy (j : z.2 < y)
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr j)]
  exact hy

theorem profile_slope_positive {x : ℝ} (p : 0 < x) : 0 < deriv G x := by
  have a := (positive_window_derivative hμ).2 (1,x) ⟨le_rfl,p,by simp⟩
  simpa only [firstSlope,radialWindow,↓reduceIte,derivWithin_of_mem_nhds (Ici_mem_nhds p)] using a

end SparseLaw.Slightly
