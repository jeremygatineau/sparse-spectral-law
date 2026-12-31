module

public import SparseLaw.Slightly.CriticalCoefficients

@[expose] public section


/-! # The entire critical face at order zero

Monotonicity extends the existing positive-distance convergence to the
corner. This argument needs no uniform expansion hypothesis. The explicit
remainder also gives the derivative of the limiting profile there.
-/
open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly
open SpectralEdge Stationary

/-- Right derivative at the critical corner. -/
theorem G_derivative_zero : HasDerivWithinAt G 1 (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, show Ici (0:ℝ) \ {0} = Ioi 0 by ext; simp,
    tendsto_iff_norm_sub_tendsto_zero]
  have H : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have bound : Tendsto (fun x : ℝ => 1000*x^2 + 3/2*x) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((H.pow 2).const_mul 1000).add (H.const_mul (3/2:ℝ))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ bound
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/10)] with x hx
  have h := hx.1
  rw [Real.norm_eq_abs, slope_def_field, G_zero, sub_zero, sub_zero, div_sub' h.ne',
    abs_div, abs_of_pos h, div_le_iff₀ h]
  obtain ⟨a,b⟩ := abs_le.mp (G_near_zero h.le hx.2)
  apply abs_le.mpr
  constructor <;> linarith [sq_nonneg x]

theorem G_cont_closed : ContinuousOn G (Ici 0) := by
  intro x hx
  rcases (mem_Ici.mp hx).eq_or_lt with rfl | h
  · exact G_derivative_zero.continuousWithinAt
  · exact (G_cont.continuousAt (Ioi_mem_nhds h)).continuousWithinAt

variable {μ : ℝ≥0 → Measure ℂ} [∀ d, IsProbabilityMeasure (μ d)]
  (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d))

include hμ

private lemma tail_zero_mono {ε : ℝ} (he : 0 < ε) :
    tail μ ε 0 = 0 ∧ Monotone (tail μ ε) := by
  have hd : 1 < ((1+ε).toNNReal : ℝ) := by rw [Real.coe_toNNReal _ (by linarith)]; linarith
  let P := MatrixEdge.model hd (hμ _ hd)
  have eq : MatrixEdge.radial (1+ε).toNNReal (μ (1+ε).toNNReal) 1 = 1 :=
    (model_taylor P hd).1 1 le_rfl
  refine ⟨by simp [tail, eq], fun x y h => ?_⟩
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (P.mono
    (sub_le_sub_left (mul_le_mul_of_nonneg_left h he.le) _)) _) (by positivity)

/-- Convergence even when the inward distance goes to zero with the degree. -/
theorem profile_closed {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun w : ℝ × ℝ => tail μ w.1 w.2) (𝓝[>] 0 ×ˢ 𝓝[Ici 0] x) (𝓝 (G x)) := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [G_zero]
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    have g : Tendsto G (𝓝[>] 0) (𝓝 0) := by
      suffices Tendsto G (𝓝[>] 0) (𝓝 (G 0)) by simpa [G_zero] using this
      exact (G_cont_closed 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    obtain ⟨a, ha, h⟩ := (eventually_mem_nhdsWithin.and (g.eventually (gt_mem_nhds he))).exists
    have a0 : 0 < a := ha
    have l := (profile_at hμ a0).eventually (gt_mem_nhds h)
    have T : ∀ᶠ w : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[Ici 0] 0, 0 < w.1 ∧ tail μ w.1 a < ε :=
      tendsto_fst.eventually (eventually_mem_nhdsWithin.and l)
    have A : ∀ᶠ w : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[Ici 0] 0, 0 ≤ w.2 ∧ w.2 < a :=
      tendsto_snd.eventually (eventually_mem_nhdsWithin.and
        ((gt_mem_nhds a0).filter_mono nhdsWithin_le_nhds))
    filter_upwards [T,A] with w hw hy
    obtain ⟨z,m⟩ := tail_zero_mono hμ hw.1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (z ▸ m hy.1 : 0 ≤ tail μ w.1 w.2)]
    exact (m hy.2.le).trans_lt hw.2
  · exact (profile hμ hx).mono_left (Filter.prod_mono le_rfl nhdsWithin_le_nhds)

/-- Locally uniform convergence includes compact sets meeting zero. -/
theorem uniform_profile {K : Set ℝ} (hc : IsCompact K) (hk : K ⊆ Ici 0) :
    TendstoUniformlyOn (tail μ) G (𝓝[>] 0) K := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  have f := (profile_closed hμ (hk hx)).mono_left (Filter.prod_mono le_rfl (nhdsWithin_mono x hk))
  have g := ((G_cont_closed.mono hk) x hx).tendsto
  exact ((g.comp tendsto_snd).prodMk_nhds f).mono_right (nhds_le_uniformity _)

/-- Joint continuity at every point of the critical side in the actual
closed window, allowing arbitrary interlacing of degrees one and above. -/
theorem window_at_one {x : ℝ} (hx : 0 ≤ x) :
    ContinuousWithinAt (radialWindow μ) RadialTaylor.window (1,x) := by
  let A := {z : ℝ × ℝ | z.1 = 1 ∧ 0 ≤ z.2}
  let B := {z : ℝ × ℝ | 1 < z.1 ∧ 0 ≤ z.2}
  have inc : RadialTaylor.window ⊆ A ∪ B := by
    intro z hz
    rcases hz.1.eq_or_lt with e|h
    · exact .inl ⟨e.symm,hz.2.1⟩
    · exact .inr ⟨h,hz.2.1⟩
  apply ContinuousWithinAt.mono _ inc
  apply ContinuousWithinAt.union
  · have Y : Tendsto Prod.snd (𝓝[A] (1,x)) (𝓝[Ici 0] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuousAt_snd.continuousWithinAt,
        eventually_mem_nhdsWithin.mono fun _ h => h.2⟩
    change Tendsto _ _ (𝓝 (radialWindow μ (1,x)))
    rw [show radialWindow μ (1,x) = G x by simp [radialWindow]]
    refine ((G_cont_closed x hx).tendsto.comp Y).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [radialWindow,hz.1]
  · have Y : Tendsto Prod.snd (𝓝[B] (1,x)) (𝓝[Ici 0] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuousAt_snd.continuousWithinAt,
        eventually_mem_nhdsWithin.mono fun _ h => h.2⟩
    have D : Tendsto (fun z => z.1-1) (𝓝[B] (1,x)) (𝓝[>] (0:ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun _ h => sub_pos.mpr h.1⟩
      simpa using (continuousAt_fst.continuousWithinAt (s := B) (x := (1,x))).tendsto.sub_const (1:ℝ)
    change Tendsto _ _ (𝓝 (radialWindow μ (1,x)))
    rw [show radialWindow μ (1,x) = G x by simp [radialWindow]]
    refine ((profile_closed hμ hx).comp (D.prodMk Y)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [radialWindow,hz.1.ne',tail,div_eq_inv_mul]

end SparseLaw.Slightly
