module

public import SparseLaw.Slope.InteriorDensity
public import SparseLaw.Slope.Main

@[expose] public section


/-! # The left derivative through the outer circle

At the edge the radial law has left derivative 1−1/d. Joining this
value to the positive continuous derivative inside gives a strictly
positive minimum on every closed interval [l,1] with l > 0.
-/
open MeasureTheory Filter Topology Set
open scoped NNReal ContDiff
noncomputable section
namespace SparseLaw.Slope
open MatrixEdge PlanarEdge
variable {d : ℝ≥0} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hd : 1 < (d:ℝ)) (hw : SpectralEdge.ModelEdge.Weak d μ)
include hd hw

lemma left_slope : HasDerivWithinAt (radial d μ) (1-1/(d:ℝ)) (Iic 1) 1 := by
  obtain ⟨ρ,p,_,f,_,_,e,D,_⟩ := radial_data hd hw
  have r := sub_lt_self (1:ℝ) p
  rw [← e]
  exact (D 1 ⟨r.le,le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE r)

theorem closed_slope :
    ContinuousOn (derivWithin (radial d μ) (Iic 1)) (Ioc (0:ℝ) 1) ∧
    ∀ q ∈ Ioc (0:ℝ) 1,
      HasDerivWithinAt (radial d μ) (derivWithin (radial d μ) (Iic 1) q) (Iic 1) q ∧
      0 < derivWithin (radial d μ) (Iic 1) q := by
  have E := (left_slope hd hw).derivWithin (uniqueDiffWithinAt_Iic _)
  obtain ⟨_,D,C,_⟩ := interior_density hd hw
  constructor
  · intro q hq
    rcases hq.2.eq_or_lt with rfl|h
    · refine ContinuousWithinAt.mono ?_ (show Ioc (0:ℝ) 1 ⊆ Iic 1 from Ioc_subset_Iic_self)
      rw [ContinuousWithinAt,← nhdsLT_sup_nhdsWithin_singleton,nhdsWithin_singleton,tendsto_sup]
      refine ⟨?_,tendsto_pure_nhds _ _⟩
      rw [E]
      refine (slope_at_edge hd hw).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (derivWithin_of_mem_nhds (Iic_mem_nhds hy)).symm
    have i : q ∈ Ioo (0:ℝ) 1 := ⟨hq.1,h⟩
    refine ContinuousAt.continuousWithinAt
      ((C.continuousAt (isOpen_Ioo.mem_nhds i)).congr ?_)
    filter_upwards [gt_mem_nhds h] with y hy
    exact (derivWithin_of_mem_nhds (Iic_mem_nhds hy)).symm
  intro q hq
  rcases hq.2.eq_or_lt with rfl|h
  · rw [E]
    exact ⟨left_slope hd hw,sub_pos.mpr ((div_lt_one (zero_lt_one.trans hd)).mpr hd)⟩
  rw [derivWithin_of_mem_nhds (Iic_mem_nhds h)]
  obtain ⟨i,j⟩ := D q ⟨hq.1,h⟩
  exact ⟨i.hasDerivWithinAt,j⟩

theorem lower_closed {l : ℝ} (hl : 0 < l) (u : l ≤ 1) :
    ∃ c > 0, ∀ q ∈ Icc l 1, c ≤ derivWithin (radial d μ) (Iic 1) q := by
  obtain ⟨C,D⟩ := closed_slope hd hw
  have s : Icc l 1 ⊆ Ioc (0:ℝ) 1 := fun _ h => ⟨hl.trans_le h.1,h.2⟩
  obtain ⟨x,h,k⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr u) (C.mono s)
  exact ⟨_,(D x (s h)).2,fun _ h => k h⟩

theorem lower_interior {l : ℝ} (hl : 0 < l) (u : l < 1) :
    ∃ c > 0, ∀ q ∈ Ico l 1, c ≤ deriv (radial d μ) q := by
  obtain ⟨c,h,H⟩ := lower_closed hd hw hl u.le
  refine ⟨c,h,fun q hq => ?_⟩
  rw [← derivWithin_of_mem_nhds (f := radial d μ) (Iic_mem_nhds hq.2)]
  exact H _ (Ico_subset_Icc_self hq)

theorem radial_closed_c1 : ContDiffOn ℝ 1 (radial d μ) (Ioc (0:ℝ) 1) := by
  obtain ⟨C,D⟩ := closed_slope hd hw
  rw [show (1 : ℕ∞ω) = 0+1 from rfl,contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ioc 0 1),
    contDiffOn_zero]
  have h q (i : q ∈ Ioc (0:ℝ) 1) := (D q i).1.mono (show Ioc (0:ℝ) 1 ⊆ Iic 1 from Ioc_subset_Iic_self)
  exact ⟨fun q i => (h q i).differentiableWithinAt,by simp,C.congr
    (fun q i => (h q i).derivWithin (uniqueDiffOn_Ioc _ _ q i))⟩

end SparseLaw.Slope
