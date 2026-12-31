module

public import SparseLaw.Slope.CornerSlope
public import SparseLaw.Slope.FixedWindow

@[expose] public section


/-! # The uniform first-order limit, including the outer circle -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly
open SpectralEdge RadialTaylor
variable {μ : ℝ≥0 → Measure ℂ} [∀ d, IsProbabilityMeasure (μ d)]
  (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d))
include hμ

theorem uniform_first {K : Set ℝ} (k : IsCompact K) (p : K ⊆ Ici 0) :
    TendstoUniformlyOn (fun d x => firstSlope μ (d,x)) (derivWithin G (Ici 0))
      (𝓝[>] (1:ℝ)) K := by
  simpa only [iteratedDerivWithin_one] using!
    uniform_of_continuous (μ := μ) k p 1 (by
      simpa only [iteratedDerivWithin_one] using! (window_first hμ).1)

theorem uniform_density {K : Set ℝ} (k : IsCompact K) (p : K ⊆ Ici 0) :
    TendstoUniformlyOn (fun d x => derivWithin (MatrixEdge.radial d.toNNReal (μ d.toNNReal))
      (Iic 1) (1-(d-1)*x)/(d-1)) (derivWithin G (Ici 0)) (𝓝[>] (1:ℝ)) K := by
  obtain ⟨u,w⟩ := k.bddAbove
  have j : Tendsto (fun d => (d-1)*u) (𝓝[>] (1:ℝ)) (𝓝 0) := by
    simpa using (show ContinuousAt (fun d : ℝ => (d-1)*u) 1 by
      fun_prop).continuousWithinAt (s := Ioi 1) |>.tendsto
  apply (uniform_first hμ k p).congr
  filter_upwards [self_mem_nhdsWithin,j.eventually (gt_mem_nhds one_pos)]
    with d (h : 1 < d) m x hx
  have e := Real.coe_toNNReal d (zero_lt_one.trans h).le
  have i : 1 < (d.toNNReal:ℝ) := by rwa [e]
  have a : (d-1)*x < 1 :=
    (mul_le_mul_of_nonneg_left (w hx) (sub_pos.mpr h).le).trans_lt m
  simpa only [firstSlope,e] using ((fixed_window i (hμ _ i)).2 x
    ⟨p hx,by rwa [e]⟩).2.2

theorem window_minimum {K : Set (ℝ × ℝ)} (k : IsCompact K) (p : K ⊆ window) :
    ∃ c > (0:ℝ), ∀ z ∈ K, c ≤ firstSlope μ z := by
  obtain ⟨h,j⟩ := window_first hμ
  rcases K.eq_empty_or_nonempty with rfl|m
  · exact ⟨1,one_pos,by simp⟩
  obtain ⟨z,hz,b⟩ := k.exists_isMinOn m (h.mono p)
  exact ⟨_,(j z (p hz)).2,fun _ i => b i⟩

end SparseLaw.Slightly
