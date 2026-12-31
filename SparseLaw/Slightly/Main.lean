module

public import SparseLaw.Edge.Matrix
public import SparseLaw.Slightly.Profile

@[expose] public section


/-! # The barely supercritical profile

Let F_d be the radial distribution function of a weak limit of the empirical spectral measures, in
normalized squared radius. As ε ↓ 0 and y → x > 0 one has ε⁻² (1 - F_{1+ε}(1 - ε y)) → G(x) (`profile`), so
the convergence is locally uniform on (0,∞). Hence G is continuous (`G_cont`) and nondecreasing (`G_mono`)
on (0,∞). -/
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace SparseLaw.Slightly
open Stationary SpectralEdge

/-- The rescaled radial tail of limits μ_d. -/
def tail (μ : ℝ≥0 → Measure ℂ) (ε y : ℝ) : ℝ :=
  (ε^2)⁻¹ * (1 - MatrixEdge.radial (1+ε).toNNReal (μ (1+ε).toNNReal) (1 - ε*y))

variable {μ : ℝ≥0 → Measure ℂ} [∀ d, IsProbabilityMeasure (μ d)]

/-- **The barely supercritical profile.** -/
theorem profile (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun w : ℝ × ℝ => tail μ w.1 w.2) (𝓝[>] 0 ×ˢ 𝓝 x) (𝓝 (G x)) := by
  refine tendsto_of_seq_tendsto fun w hw => ?_
  obtain ⟨h1, h2⟩ := tendsto_prod_iff'.1 hw
  obtain ⟨h1, h3⟩ := tendsto_nhdsWithin_iff.1 h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 h3
  rw [← tendsto_add_atTop_iff_nat N]
  have e0 k : 0 < (w (k+N)).1 := hN _ (Nat.le_add_left _ _)
  have hd k : (((1+(w (k+N)).1).toNNReal : ℝ≥0) : ℝ) = 1 + (w (k+N)).1 :=
      Real.coe_toNNReal _ (by linarith [e0 k])
  have hd1 k : 1 < (((1+(w (k+N)).1).toNNReal : ℝ≥0) : ℝ) := by rw [hd]; linarith [e0 k]
  have sh := tendsto_add_atTop_nat N
  exact profile_seq (fun k => MatrixEdge.model (hd1 k) (hμ _ (hd1 k))) e0 (h1.comp sh) hd (h2.comp sh) hx

/-- Convergence at a fixed x. -/
theorem profile_at (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ => tail μ ε x) (𝓝[>] (0:ℝ)) (𝓝 (G x)) := by
  have h := profile hμ hx
  generalize G x = g at h ⊢
  generalize tail μ = f at h ⊢
  exact h.comp (tendsto_id.prodMk tendsto_const_nhds)

/-- There are limits for all d > 1. -/
private lemma limits : ∃ μ : ℝ≥0 → Measure ℂ, (∀ d, IsProbabilityMeasure (μ d)) ∧
    ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d) := by
  classical
  refine ⟨fun d => if h : 1 < (d:ℝ) then MatrixEdge.spectralLaw h else Measure.dirac 0, fun d => ?_,
      fun d h => ?_⟩
  · dsimp only; split_ifs <;> infer_instance
  · simp only [dite_eq_left h]; exact MatrixEdge.spectralWeak h

/-- The profile is nondecreasing. -/
theorem G_mono : MonotoneOn G (Ioi 0) := by
  intro x hx y hy h
  obtain ⟨μ, p, hμ⟩ := limits
  refine le_of_tendsto_of_tendsto (profile_at hμ hx) (profile_at hμ hy) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (e0 : 0 < ε)
  have hd : 1 < (((1+ε).toNNReal : ℝ≥0) : ℝ) := by rw [Real.coe_toNNReal _ (by linarith)]; linarith
  have := (MatrixEdge.model hd (hμ _ hd)).mono (sub_le_sub_left (mul_le_mul_of_nonneg_left h e0.le) 1)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left this 1) (by positivity)

/-- The profile is continuous. -/
theorem G_cont : ContinuousOn G (Ioi 0) := by
  intro x hx
  obtain ⟨μ, p, hμ⟩ := limits
  refine ContinuousAt.continuousWithinAt (Metric.tendsto_nhds.2 fun r hr => ?_)
  have h := ((eventually_swap_iff.1 (Metric.tendsto_nhds.1 (profile hμ hx) _ (half_pos hr))).curry).and
      (lt_mem_nhds (mem_Ioi.1 hx))
  filter_upwards [h] with y ⟨h, hy⟩
  exact (le_of_tendsto ((profile_at hμ hy).dist tendsto_const_nhds) (h.mono fun _ h => h.le)).trans_lt
      (half_lt_self hr)

end SparseLaw.Slightly
