module

public import SparseLaw.Slope.MovingRadial

@[expose] public section


/-! # The value on the whole window, including both sides -/
open MeasureTheory Filter Topology Set
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly
open SpectralEdge Slope.Survival
variable {μ : ℝ≥0 → Measure ℂ} [∀ d, IsProbabilityMeasure (μ d)]
  (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d))
include hμ

theorem joint_radial {d q : ℝ} (hd : 1 < d) (hq : 0 < q) :
    ContinuousAt (fun z : ℝ × ℝ => MatrixEdge.radial z.1.toNNReal (μ z.1.toNNReal) z.2) (d,q) := by
  have dp : 1 < (d.toNNReal:ℝ) := by rwa [Real.coe_toNNReal _ (zero_lt_one.trans hd).le]
  refine tendsto_iff_seq_tendsto.mpr fun z Z => ?_
  obtain ⟨N,H⟩ := eventually_atTop.1 (Z.fst_nhds.eventually (lt_mem_nhds hd))
  let D := fun n => (z (n+N)).1.toNNReal
  have L : Tendsto (fun n => (D n:ℝ)) atTop (𝓝 (d.toNNReal:ℝ)) :=
    (show Continuous (fun t : ℝ => (t.toNNReal:ℝ)) by fun_prop).continuousAt.tendsto.comp
      (Z.fst_nhds.comp (tendsto_add_atTop_nat N))
  have p (n) : 1 < (D n:ℝ) := by
    have h : 1 < (z (n+N)).1 := H _ (by omega)
    unfold D
    rwa [Real.coe_toNNReal _ (zero_lt_one.trans h).le]
  rw [← tendsto_add_atTop_iff_nat N]
  exact moving_radial dp p L hμ hq (Z.snd_nhds.comp (tendsto_add_atTop_nat N))

theorem window_value : ContinuousOn (radialWindow μ) RadialTaylor.window := by
  intro z hz
  rcases hz.1.eq_or_lt with h|hd
  · obtain ⟨d,x⟩ := z
    change (1:ℝ) = d at h
    subst d
    exact window_at_one hμ hz.2.1
  refine ContinuousAt.continuousWithinAt ?_
  let P := fun z : ℝ × ℝ => (z.1,1-(z.1-1)*z.2)
  let f := fun z : ℝ × ℝ => MatrixEdge.radial z.1.toNNReal (μ z.1.toNNReal) z.2
  have j : ContinuousAt f (P z) := joint_radial hμ hd (sub_pos.mpr hz.2.2)
  have l : ContinuousAt (f ∘ P) z := j.tendsto.comp (show ContinuousAt P z by unfold P; fun_prop).tendsto
  have e : radialWindow μ =ᶠ[𝓝 z] fun y =>
      (1-MatrixEdge.radial y.1.toNNReal (μ y.1.toNNReal) (1-(y.1-1)*y.2))/(y.1-1)^2 := by
    filter_upwards [(continuous_fst.tendsto z).eventually (lt_mem_nhds hd)] with w h
    simp [radialWindow,h.ne']
  exact ContinuousAt.congr ((continuousAt_const.sub l).div
    (show ContinuousAt (fun y : ℝ × ℝ => (y.1-1)^2) z by fun_prop)
    (pow_ne_zero 2 (sub_pos.mpr hd).ne')) e.symm

end SparseLaw.Slightly
