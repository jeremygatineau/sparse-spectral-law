module

public import SparseLaw.Slope.CornerWindow

@[expose] public section


/-! # Uniform first derivative at the corner, including x = 0 -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly
open SpectralEdge Slope Slope.Survival

variable {μ : ℝ≥0 → Measure ℂ} [∀ d, IsProbabilityMeasure (μ d)]
  (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d))
include hμ

theorem corner_error {D : ℝ} (b : 1 < D) :
    ∃ r > (0:ℝ), ∃ C > (0:ℝ), ∀ d ∈ Icc (1:ℝ) D, ∀ x ∈ Ico (0:ℝ) r,
      |firstSlope μ (d,x) - 1/d| ≤ C*x := by
  obtain ⟨r,p,C,c,h⟩ := corner_above hμ b
  refine ⟨r,p,C,c,?_⟩
  intro d hd x hx
  rcases hx.1.eq_or_lt with e|j
  · subst x; simp [window_at_edge hμ hd.1]
  rcases hd.1.eq_or_lt with e|i
  · subst d
    have a := vertical_inside j
    have t : Tendsto (fun d => (d,x)) (𝓝[>] (1:ℝ)) (𝓝[interiorWindow] (1,x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(tendsto_nhdsWithin_iff.mp a).1,
        (tendsto_nhdsWithin_iff.mp a).2.mono fun _ z => in_positive z⟩
    have l := ((positive_window_derivative hμ).1 _ (show (1,x) ∈ interiorWindow from
      ⟨le_rfl,j,by simp⟩)).tendsto.comp t
    have k : Tendsto (fun d : ℝ => 1/d) (𝓝[>] 1) (𝓝 (1/(1:ℝ))) :=
      (show ContinuousAt (fun d : ℝ => 1/d) 1 by fun_prop (disch := norm_num)).continuousWithinAt
    exact le_of_tendsto (l.sub k).abs
      ((show ∀ᶠ d in 𝓝[>] (1:ℝ), d ∈ Ioc 1 D from Ioc_mem_nhdsGT b).mono fun d m => h d m x ⟨j,hx.2⟩)
  exact h d ⟨i,hd.2⟩ x ⟨j,hx.2⟩

theorem window_first :
    ContinuousOn (firstSlope μ) RadialTaylor.window ∧
    ∀ z ∈ RadialTaylor.window, HasDerivWithinAt (fun y => radialWindow μ (z.1,y))
      (firstSlope μ z) (Ici 0) z.2 ∧ 0 < firstSlope μ z := by
  obtain ⟨c,p⟩ := positive_window_derivative hμ
  constructor
  · rintro ⟨d,x⟩ ⟨hd,hx,w⟩
    rcases (show 0 ≤ x from hx).eq_or_lt with rfl|j
    · have a : 1 ≤ d := hd
      have y := zero_lt_one.trans_le a
      obtain ⟨r,rp,C,_,h⟩ := corner_error hμ (show 1 < d+1 by linarith)
      let l := 𝓝[RadialTaylor.window] (d,(0:ℝ))
      have m : Tendsto id l (𝓝 (d,(0:ℝ))) := nhdsWithin_le_nhds
      have g := (tendsto_const_nhds (x := (1:ℝ))).div m.fst_nhds y.ne'
      have e : Tendsto (fun z : ℝ × ℝ => firstSlope μ z - 1/z.1) l (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (show Tendsto (fun z : ℝ × ℝ => C*z.2) l (𝓝 0) by
          simpa using m.snd_nhds.const_mul C)
        filter_upwards [self_mem_nhdsWithin,m.fst_nhds.eventually
          (gt_mem_nhds (by linarith : d < d+1)),m.snd_nhds.eventually (gt_mem_nhds rp)]
          with z hz i k using h _ ⟨hz.1,i.le⟩ _ ⟨hz.2.1,k⟩
      rw [ContinuousWithinAt,window_at_edge hμ a]
      simpa only [Pi.div_apply,id_eq,sub_add_cancel,zero_add] using! e.add g
    · apply (c _ ⟨hd,j,w⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        ((continuous_snd.tendsto (d,x)).eventually (lt_mem_nhds j))]
        with z h e using ⟨h.1,e,h.2.2⟩
  rintro ⟨d,x⟩ ⟨hd,hx,w⟩
  rcases (show 0 ≤ x from hx).eq_or_lt with rfl|j
  · have a : 1 ≤ d := hd
    have y := zero_lt_one.trans_le a
    rw [window_at_edge hμ a]
    have i : 1 ≤ (d.toNNReal:ℝ) := by rwa [Real.coe_toNNReal _ y.le]
    exact ⟨by simpa only [Real.coe_toNNReal _ y.le] using window_slope (μ := μ) i (hμ _),
      one_div_pos.mpr y⟩
  have i : (d,x) ∈ interiorWindow := ⟨hd,j,w⟩
  have m := positive_deriv hμ i
  exact ⟨m.hasDerivWithinAt.congr_deriv
    (m.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ j.le)).symm,p _ i⟩

end SparseLaw.Slightly
