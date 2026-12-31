module

public import SparseLaw.Slope.PositiveDerivative

@[expose] public section


/-! # Uniform convergence of the scaled radial density on positive compact sets -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly
open SpectralEdge Slope.Survival
variable {μ : ℝ≥0 → Measure ℂ} [∀ d, IsProbabilityMeasure (μ d)]
  (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d))
include hμ

lemma profile_slope_cont {x : ℝ} (p : 0 < x) : ContinuousAt (deriv G) x := by
  have l : Tendsto (fun y => ((1:ℝ),y)) (𝓝 x) (𝓝[interiorWindow] (1,x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds tendsto_id,
      (lt_mem_nhds p).mono fun _ h => ⟨le_rfl,h,by simp⟩⟩
  have h := (extended_cont hμ _ (show (1,x) ∈ interiorWindow from
    ⟨le_rfl,p,by simp⟩)).tendsto.comp l
  rw [extended_at_one hμ p,← (profile_derivative hμ p).deriv] at h
  refine h.congr' ?_
  filter_upwards [lt_mem_nhds p] with y hy
  exact (extended_at_one hμ hy).trans (profile_derivative hμ hy).deriv.symm

theorem uniform_positive_window {K : Set ℝ} (k : IsCompact K) (a : K ⊆ Ioi 0) :
    TendstoUniformlyOn (fun d x => deriv (MatrixEdge.radial d.toNNReal (μ d.toNNReal))
      (1-(d-1)*x)/(d-1)) (deriv G) (𝓝[>] (1:ℝ)) K := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact k,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  have p : 0 < x := a hx
  have i := (inside_product p).mono_left
    (Filter.prod_mono le_rfl (nhdsWithin_le_nhds (s := K)))
  have j := (slope_limit hμ p).comp i
  rw [← (profile_derivative hμ p).deriv] at j
  have l := (profile_slope_cont hμ p).tendsto.comp (tendsto_nhdsWithin_iff.mp i).1.snd_nhds
  refine ((l.prodMk_nhds j).mono_right (nhds_le_uniformity _)).congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp i).2] with z h
  exact Prod.ext rfl ((first_deriv hμ h).unique (window_derivative hμ h.1 h.2.1 h.2.2))

theorem lower_positive_window {K : Set (ℝ × ℝ)} (k : IsCompact K) (a : K ⊆ interiorWindow) :
    ∃ c > (0:ℝ), ∀ z ∈ K, c ≤ firstSlope μ z := by
  obtain ⟨h,p⟩ := positive_window_derivative hμ
  rcases K.eq_empty_or_nonempty with rfl|m
  · exact ⟨1,one_pos,by simp⟩
  obtain ⟨z,hz,b⟩ := k.exists_isMinOn m (h.mono a)
  exact ⟨_,p z (a hz),fun _ i => b i⟩

end SparseLaw.Slightly
