module

public import SparseLaw.Slightly.Expansion
public import SparseLaw.Slightly.Main
public import SparseLaw.Slightly.RadialTaylor

@[expose] public section


/-! # Matching the radial coefficients to the critical profile

The three explicit limits use only the rational recursion. For all orders
the proof needs a locally uniform expansion.
Here that input is an explicit hypothesis on the actual rescaled tail.
-/
open Filter Topology Set MeasureTheory Asymptotics
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly
open Stationary SpectralEdge RadialTaylor

/-- The coefficient of x^j after changing h to (d-1)x and dividing the
tail by (d-1)². This convention also works for j = 1. -/
def scaled (j : ℕ) (d : ℝ) := (d-1)^j * edgeCoefficient d j / (d-1)^2

theorem scaled_one : Tendsto (scaled 1) (𝓝[>] 1) (𝓝 1) := by
  have l : Tendsto (fun d : ℝ => 1/d) (𝓝[>] 1) (𝓝 1) := by
    simpa using (show Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1) from nhdsWithin_le_nhds).inv₀ one_ne_zero
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 1 < d)
  have := sub_pos.mpr hd
  rw [scaled, edgeCoefficient_one hd]
  field_simp

theorem scaled_two : Tendsto (scaled 2) (𝓝[>] 1) (𝓝 (3/2)) := by
  have L : ContinuousAt (fun d : ℝ => (d+2)/(d*(d+1))) 1 := by fun_prop (disch := norm_num)
  have l := L.continuousWithinAt (s := Ioi 1) |>.tendsto
  norm_num at l
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 1 < d)
  have := sub_pos.mpr hd
  rw [scaled, edgeCoefficient_two hd]
  field_simp

/-- The last calculation, before identifying the coefficient of G. -/
theorem scaled_three : Tendsto (scaled 3) (𝓝[>] 1) (𝓝 (-15/2)) := by
  have L : ContinuousAt (fun d : ℝ =>
      -(5*d^4 + 18*d^3 + 28*d^2 + 26*d + 13) / (d*(d+1)^2*(d^2+d+1))) 1 := by
    fun_prop (disch := norm_num)
  have l := L.continuousWithinAt (s := Ioi 1) |>.tendsto
  norm_num at l
  rw [neg_div]
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 1 < d)
  have := sub_pos.mpr hd
  have : 0 < d := by linarith
  rw [scaled, edgeCoefficient_three hd]
  field_simp
  ring

/-- The rescaled tail, including the critical face. -/
def radialWindow (μ : ℝ≥0 → Measure ℂ) (z : ℝ × ℝ) : ℝ :=
  if z.1 = 1 then G z.2 else
    (1 - MatrixEdge.radial z.1.toNNReal (μ z.1.toNNReal) (1 - (z.1-1)*z.2)) / (z.1-1)^2

variable {μ : ℝ≥0 → Measure ℂ} [∀ d, IsProbabilityMeasure (μ d)]
  {t : ℝ × ℝ → ℕ → ℝ}

private lemma origin {d : ℝ} (hd : 1 ≤ d) : (d, (0:ℝ)) ∈ window :=
  ⟨hd, le_rfl, by simp⟩

/-- Scale the fixed-degree tail series. Its error constant may depend on degree. -/
theorem scaled_series (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d))
    {d : ℝ} (hd : 1 < d) :
    TailSeries (fun q => 1 - radialWindow μ (d,1-q)) (fun j => scaled j d) := by
  have e := sub_pos.mpr hd
  have cd : (d.toNNReal : ℝ) = d := Real.coe_toNNReal _ (by linarith)
  have hd' : 1 < (d.toNNReal : ℝ) := cd.symm ▸ hd
  let F := fun q => 1 - radialWindow μ (d, 1-q)
  change TailSeries F _
  intro n
  obtain ⟨C, HC⟩ := (MatrixEdge.tailSeries_edgeCoefficient hd' (hμ _ hd') n).bound
  refine IsBigO.of_bound (C * |d-1|^(n+1) / (d-1)^2) ?_
  have H : Tendsto (fun h => (d-1)*h) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul (d-1)
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h) using mul_pos e hh
  filter_upwards [H.eventually HC] with h hh
  have A : ∑ k ∈ Finset.range (n+1), scaled k d * h^k =
      (∑ k ∈ Finset.range (n+1), edgeCoefficient d k * ((d-1)*h)^k) / (d-1)^2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by rw [scaled, mul_pow]; ring
  simp only [F, sub_sub_cancel, radialWindow, hd.ne', ite_false, A, ← sub_div,
    Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos e, mul_pow]
  simp only [cd, Real.norm_eq_abs, abs_pow, abs_mul, abs_of_pos e, mul_pow] at hh
  exact (div_le_div_of_nonneg_right hh (sq_nonneg (d-1))).trans_eq (by ring)

/-- Identify coefficients by uniqueness of the fixed-degree tail series.
The scale in the error term may depend on d in this step. -/
theorem scaled_eq (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d))
    (E : Expansions (radialWindow μ) t) {d : ℝ} (hd : 1 < d) :
    t (d,0) = fun j => scaled j d := by
  let F := fun q => 1 - radialWindow μ (d, 1-q)
  apply TailSeries.unique (F := F)
  · intro n
    obtain ⟨C, -, HC⟩ := E.error _ (origin hd.le) n
    refine IsBigO.of_bound C ?_
    have Z : Tendsto (fun _ => (d, (0:ℝ))) (𝓝[>] (0:ℝ)) (𝓝[window] (d,0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds, Eventually.of_forall fun _ => origin hd.le⟩
    have H : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    have lt : ∀ᶠ h in 𝓝[>] (0:ℝ), (d-1)*h < 1 :=
      (H.const_mul (d-1)).eventually (gt_mem_nhds (by simp : (d-1)*0 < 1))
    filter_upwards [(Z.prodMk H).eventually HC, lt, self_mem_nhdsWithin] with h hh hl (hp : 0 < h)
    have hm : move (d,0) h ∈ window := by simpa [move] using
      (show (d,h) ∈ window from ⟨hd.le,hp.le,hl⟩)
    simpa [F, move, Real.norm_eq_abs, abs_pow] using hh hm
  · exact scaled_series hμ hd

/-- All scaled limits, conditional only on the still missing uniform
expansions for the rescaled radial law. -/
theorem scaled_limit (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d))
    (E : Expansions (radialWindow μ) t) (j : ℕ) :
    Tendsto (scaled j) (𝓝[>] 1)
      (𝓝 (iteratedDerivWithin j G (Ici 0) 0 / j.factorial)) := by
  have H : Tendsto (fun d : ℝ => (d, (0:ℝ))) (𝓝[>] 1) (𝓝[window] (1,0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (show Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1) from nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with d (hd : 1 < d) using origin hd.le
  have eq : iteratedDerivWithin j G (Ici 0) 0 = j.factorial * t (1,0) j := by
    simpa [radialWindow] using E.iterated j (origin le_rfl)
  rw [eq, mul_div_cancel_left₀ _ (by positivity)]
  refine ((E.continuous j _ (origin le_rfl)).tendsto.comp H).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 1 < d) using congrFun (scaled_eq hμ E hd) j

/-- Conditional identification of the third derivative, unlike the
unconditional limit of the rational coefficient in `scaled_three`. -/
theorem critical_cubic (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d))
    (E : Expansions (radialWindow μ) t) :
    (fun x => G x - (x + 3/2*x^2 - 15/2*x^3)) =O[𝓝[>] 0] fun x => x^4 := by
  have H (j : ℕ) : Tendsto (scaled j) (𝓝[>] 1) (𝓝 (t (1,0) j)) := by
    have A := scaled_limit hμ E j
    have eq : iteratedDerivWithin j G (Ici 0) 0 = j.factorial * t (1,0) j := by
      simpa [radialWindow] using E.iterated j (origin le_rfl)
    rwa [eq, mul_div_cancel_left₀ _ (by positivity)] at A
  have h₁ := tendsto_nhds_unique (H 1) scaled_one
  have h₂ := tendsto_nhds_unique (H 2) scaled_two
  have h₃ := tendsto_nhds_unique (H 3) scaled_three
  have h₀ : t (1,0) 0 = 0 := by simpa [radialWindow, G_zero] using E.value _ (origin le_rfl)
  obtain ⟨C, -, hC⟩ := E.error _ (origin le_rfl) 3
  refine IsBigO.of_bound C ?_
  have Z : Tendsto (fun _ => ((1,0) : ℝ × ℝ)) (𝓝[>] (0:ℝ)) (𝓝[window] (1,0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds, Eventually.of_forall fun _ => origin le_rfl⟩
  have H' : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [(Z.prodMk H').eventually hC, self_mem_nhdsWithin] with x hx (hp : 0 < x)
  have h := hx (by simp [move, window, hp.le])
  simp only [move, zero_add, radialWindow, ↓reduceIte, Finset.sum_range_succ,
    Finset.sum_range_zero, h₀, h₁, h₂, h₃, id_eq] at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  convert h using 2
  ring

omit [∀ d, IsProbabilityMeasure (μ d)] in
/-- Joint continuity at degree one implies locally uniform convergence of
each derivative. No differentiability with respect to degree is assumed. -/
theorem uniform_of_continuous
    {K : Set ℝ} (hK : IsCompact K) (hk : K ⊆ Ici 0) (j : ℕ)
    (c : ContinuousOn (fun z : ℝ × ℝ =>
      iteratedDerivWithin j (fun y => radialWindow μ (z.1,y)) (Ici 0) z.2) window) :
    TendstoUniformlyOn (fun d x => iteratedDerivWithin j (fun y => radialWindow μ (d,y)) (Ici 0) x)
      (iteratedDerivWithin j G (Ici 0)) (𝓝[>] 1) K := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  have hx' : ((1,x) : ℝ × ℝ) ∈ window := ⟨le_rfl, hk hx, by simp⟩
  let l := 𝓝[>] (1:ℝ) ×ˢ 𝓝[K] x
  have D : Tendsto Prod.fst l (𝓝 (1:ℝ)) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have X : Tendsto Prod.snd l (𝓝 x) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have A : Tendsto id l (𝓝[window] (1,x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨D.prodMk_nhds X, ?_⟩
    filter_upwards [(tendsto_fst (f := 𝓝[>] (1:ℝ)) (g := 𝓝[K] x)).eventually self_mem_nhdsWithin,
      (tendsto_snd (f := 𝓝[>] (1:ℝ)) (g := 𝓝[K] x)).eventually self_mem_nhdsWithin,
      ((D.sub_const 1).mul X).eventually (gt_mem_nhds hx'.2.2)] with w hw hw' h
    exact ⟨le_of_lt hw, hk hw', h⟩
  have B : Tendsto (fun w : ℝ × ℝ => (1,w.2)) l (𝓝[window] (1,x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds X, ?_⟩
    filter_upwards [(tendsto_snd (f := 𝓝[>] (1:ℝ)) (g := 𝓝[K] x)).eventually self_mem_nhdsWithin]
      with w hw using ⟨le_rfl, hk hw, by simp⟩
  have H := (c _ hx').tendsto
  simpa only [Function.comp_def, id_eq, show (fun y => radialWindow μ (1,y)) = G by
    ext; simp [radialWindow]] using ((H.comp B).prodMk_nhds (H.comp A)).mono_right (nhds_le_uniformity _)

omit [∀ d, IsProbabilityMeasure (μ d)] in
/-- Apply the compact-convergence argument at each order supplied by the expansion. -/
theorem uniform_derivatives (E : Expansions (radialWindow μ) t)
    {K : Set ℝ} (hK : IsCompact K) (hk : K ⊆ Ici 0) (j : ℕ) :
    TendstoUniformlyOn (fun d x => iteratedDerivWithin j (fun y => radialWindow μ (d,y)) (Ici 0) x)
      (iteratedDerivWithin j G (Ici 0)) (𝓝[>] 1) K :=
  uniform_of_continuous hK hk j (E.joint j)

end SparseLaw.Slightly
