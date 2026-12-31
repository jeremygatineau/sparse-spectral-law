module

public import SparseLaw.Slope.ClosedSlope

@[expose] public section


/-! # Positive continuous inward derivative at fixed degree

Use the left derivative of the radial law throughout. The affine
argument maps the closed positive ray into the left half-line through
one, including when the inward distance is zero.
-/
open MeasureTheory Filter Topology Set
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly
open MatrixEdge Slope
variable {d : ℝ≥0} {μ : ℝ≥0 → Measure ℂ} [IsProbabilityMeasure (μ d)]
    (hd : 1 < (d:ℝ)) (hw : SpectralEdge.ModelEdge.Weak d (μ d))
include hd hw

theorem fixed_window :
    let w := fun x => radialWindow μ (d,x)
    let J := {x : ℝ | 0 ≤ x ∧ ((d:ℝ)-1)*x < 1}
    ContinuousOn (derivWithin w (Ici 0)) J ∧
    ∀ x ∈ J, HasDerivWithinAt w (derivWithin w (Ici 0) x) (Ici 0) x ∧
      0 < derivWithin w (Ici 0) x ∧
      derivWithin w (Ici 0) x = derivWithin (radial d (μ d)) (Iic 1) (1-((d:ℝ)-1)*x)/((d:ℝ)-1) := by
  intro w J
  have e := sub_pos.mpr hd
  let q := fun x : ℝ => 1-((d:ℝ)-1)*x
  have i : MapsTo q (Ici 0) (Iic 1) := fun x h => sub_le_self _ (mul_nonneg e.le h)
  have j : MapsTo q J (Ioc 0 1) := fun x h => ⟨sub_pos.mpr h.2,i h.1⟩
  obtain ⟨C,D⟩ := closed_slope hd hw
  let f := fun x => derivWithin (radial d (μ d)) (Iic 1) (q x)/((d:ℝ)-1)
  have L (x : ℝ) (h : x ∈ J) : HasDerivWithinAt w (f x) (Ici 0) x := by
    have Q := (((hasDerivAt_id' x).const_mul ((d:ℝ)-1)).const_sub 1).hasDerivWithinAt
      (s := Ici (0:ℝ))
    have H := (((D _ (j h)).1.comp x (h := q) Q i).const_sub 1).div_const (((d:ℝ)-1)^2)
    simp only [w,radialWindow,hd.ne',ite_false,Real.toNNReal_coe]
    exact H.congr_deriv (by unfold f; field_simp)
  have E x (h : x ∈ J) := (L x h).derivWithin (uniqueDiffOn_Ici _ _ h.1)
  have c : ContinuousOn f J :=
    (C.comp (show ContinuousOn q J by unfold q; fun_prop) j).div_const _
  refine ⟨c.congr E,fun x h => ?_⟩
  rw [E x h]
  exact ⟨L x h,div_pos (D _ (j h)).2 e,rfl⟩

end SparseLaw.Slightly
