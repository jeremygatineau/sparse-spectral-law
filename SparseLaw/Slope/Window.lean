module

public import SparseLaw.Slope.Planar
public import SparseLaw.Slope.StarsMean
public import SparseLaw.Slightly.CriticalFace

@[expose] public section


/-! # From the window estimates to the positive planar density

For d > 1 the lower bound on secants is unconditional. The uniform
expansions are an explicit hypothesis.
The change of variable is in squared radius. It preserves one-sided
regularity at the outer circle and introduces exactly one factor d-1
in the density.
-/
open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal
noncomputable section
namespace SparseLaw.Slope
open Slightly RadialTaylor SpectralEdge MatrixEdge PlanarEdge

/-- Only the right-hand local part of the strict secant estimate is needed. -/
def PositiveSecants (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ z ∈ window, 0 < z.2 → ∃ c > 0, ∀ᶠ y in 𝓝[>] z.2,
    c * (y-z.2) ≤ f (z.1,y) - f z

variable {μ : ℝ≥0 → Measure ℂ} {t : ℝ × ℝ → ℕ → ℝ}
  (E : Expansions (radialWindow μ) t) {d : ℝ≥0} (hd : 1 < (d:ℝ))

def distIn (d : ℝ≥0) (q : ℝ) := (1-q)/((d:ℝ)-1)

include hd in
private lemma mem {q : ℝ} (hq : q ∈ Ioc (0:ℝ) 1) :
    ((d:ℝ),distIn d q) ∈ window := by
  have e := sub_pos.mpr hd
  refine ⟨hd.le,div_nonneg (sub_nonneg.mpr hq.2) e.le,?_⟩
  change ((d:ℝ)-1) * ((1-q)/((d:ℝ)-1)) < 1
  rw [mul_div_cancel₀ _ e.ne']
  linarith [hq.1]

include E hd in
private lemma rescaled (i : ℕ) {q : ℝ} (hq : q ∈ Ioc (0:ℝ) 1) :
    HasDerivWithinAt (fun r => t (d,distIn d r) i)
      (((i:ℝ)+1)*t (d,distIn d q) (i+1)*(-1/((d:ℝ)-1))) (Ioc 0 1) q := by
  have D : HasDerivAt (distIn d) (-1/((d:ℝ)-1)) q := ((hasDerivAt_id' q).const_sub 1).div_const ((d:ℝ)-1)
  have H : MapsTo (distIn d) (Ioc 0 1) (Ici 0) := fun _ h => (mem hd h).2.1
  have T := E.derivative (mem hd hq) i
  exact HasDerivWithinAt.comp (h := distIn d) q T D.hasDerivWithinAt H

include E hd in
private lemma value_eq {q : ℝ} (hq : q ∈ Ioc (0:ℝ) 1) :
    radial d (μ d) q = 1 - ((d:ℝ)-1)^2 * t (d,distIn d q) 0 := by
  have e := sub_pos.mpr hd
  rw [E.value _ (mem hd hq)]
  simp only [radialWindow, hd.ne', ite_false, Real.toNNReal_coe, distIn, mul_div_cancel₀ _ e.ne',
    sub_sub_cancel, mul_div_cancel₀ _ (pow_ne_zero 2 e.ne')]

include E hd in
/-- One interval for all orders and a derivative formula including the inside endpoint. -/
theorem smooth_from_window :
    ContDiffOn ℝ ∞ (radial d (μ d)) (Ioc 0 1) ∧
    ∀ q ∈ Ioc (0:ℝ) 1, HasDerivWithinAt (radial d (μ d))
      (((d:ℝ)-1)*t (d,distIn d q) 1) (Ioc 0 1) q := by
  have R (n i : ℕ) : ContDiffOn ℝ n (fun q => t (d,distIn d q) i) (Ioc 0 1) := by
    induction n generalizing i with
    | zero => exact contDiffOn_zero.mpr fun q h => (rescaled E hd i h).continuousWithinAt
    | succ n ih =>
      push_cast
      refine (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ioc 0 1)).mpr
        ⟨fun _ h => (rescaled E hd i h).differentiableWithinAt, by simp, ?_⟩
      exact ((contDiffOn_const.mul (ih (i+1))).mul contDiffOn_const).congr
        fun _ h => (rescaled E hd i h).derivWithin (uniqueDiffOn_Ioc _ _ _ h)
  refine ⟨(contDiffOn_const.sub (contDiffOn_const.mul
    (contDiffOn_infty.mpr (fun n => R n 0)))).congr (fun _ h => value_eq E hd h), ?_⟩
  intro q h
  have D := ((rescaled E hd 0 h).const_mul (((d:ℝ)-1)^2)).const_sub 1
  refine (D.congr (fun _ hr => value_eq E hd hr) (value_eq E hd h)).congr_deriv ?_
  have := sub_pos.mpr hd
  push_cast
  field_simp
  ring

include E in
theorem positive_from_secants (P : PositiveSecants (radialWindow μ)) {z : ℝ × ℝ}
    (hz : z ∈ window) (hx : 0 < z.2) : 0 < t z 1 := by
  obtain ⟨c,hc,H⟩ := P z hz hx
  have D := (E.derivative hz 0).hasDerivAt (Ici_mem_nhds hx)
  simp only [Nat.cast_zero,zero_add,one_mul] at D
  have M : ∀ᶠ y in 𝓝[>] z.2, (z.1,y) ∈ window := by
    have Y : Tendsto id (𝓝[>] z.2) (𝓝 z.2) := nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, (Y.const_mul (z.1-1)).eventually (gt_mem_nhds hz.2.2)]
      with y (hy : z.2 < y) h using ⟨hz.1, (hx.trans hy).le, h⟩
  refine hc.trans_le (ge_of_tendsto
    ((hasDerivAt_iff_tendsto_slope.mp D).mono_left (nhdsGT_le_nhdsNE z.2)) ?_)
  filter_upwards [H,M,self_mem_nhdsWithin] with y hy hm (h : z.2 < y)
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h), E.value _ hm, E.value _ hz]
  exact hy

include hd in
/-- Positive radial secants throughout the punctured disk at fixed degree.
The constant need not be uniform as the degree approaches one. -/
theorem interior_secants [IsProbabilityMeasure (μ d)] (hw : ModelEdge.Weak d (μ d))
    {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hu : u < 1) :
    ∃ c > 0, ∀ {q t : ℝ}, q ∈ Icc l u → t ∈ Icc l u → t < q →
      c*(q-t) ≤ radial d (μ d) q - radial d (μ d) t :=
  Stars.lower hd hl hlu hu fun _ hp => Flow.regularized_limit hd hw (hl.trans_le hp.1)
    (Flow.radial_continuous hd hw (hl.trans_le hp.1))

include hd in
/-- In particular any interior derivative that exists is strictly positive. -/
theorem interior_positive [IsProbabilityMeasure (μ d)] (hw : ModelEdge.Weak d (μ d))
    {q v : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (D : HasDerivAt (radial d (μ d)) v q) : 0 < v := by
  obtain ⟨u,qu,u1⟩ := exists_between hq.2
  obtain ⟨c,hc,H⟩ := interior_secants hd hw hq.1 qu.le u1
  refine hc.trans_le (ge_of_tendsto
    ((hasDerivAt_iff_tendsto_slope.mp D).mono_left (nhdsGT_le_nhdsNE q)) ?_)
  filter_upwards [Ioc_mem_nhdsGT qu] with r hr
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hr.1)]
  exact H ⟨hr.1.le, hr.2⟩ ⟨le_rfl,qu.le⟩ hr.1

include E hd in
/-- The radial-to-planar conclusion from the uniform expansions, with the atom. -/
theorem law_from_window [IsProbabilityMeasure (μ d)] (hw : ModelEdge.Weak d (μ d)) :
    normalized d (μ d) = ENNReal.ofReal (radial d (μ d) 0) • Measure.dirac (0:ℂ) +
      (volume.restrict {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}).withDensity
        (fun z => ENNReal.ofReal (deriv (radial d (μ d)) (‖z‖^2) / Real.pi)) := by
  have D (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) :=
    ((smooth_from_window E hd).2 q (Ioo_subset_Ioc_self hq)).hasDerivAt (Ioc_mem_nhds hq.1 hq.2)
  apply planar_with_atom hd hw (fun q hq => (D q hq).differentiableAt.hasDerivAt)
  intro q hq
  rw [(D q hq).deriv]
  exact interior_positive hd hw hq (D q hq)

/-- The inward derivative on the whole side x = 0, including d = 1.
This step needs no uniform expansion or interior secant estimate. -/
theorem window_slope [IsProbabilityMeasure (μ d)] (hd₁ : 1 ≤ (d:ℝ))
    (hw : 1 < (d:ℝ) → ModelEdge.Weak d (μ d)) :
    HasDerivWithinAt (fun x => radialWindow μ (d,x)) (1/(d:ℝ)) (Ici 0) 0 := by
  rcases hd₁.eq_or_lt with eq|h
  · simpa [radialWindow, ← eq] using G_derivative_zero
  obtain ⟨-, smooth, coeff⟩ := Stationary.model_taylor (MatrixEdge.model h (hw h)) h
  have D := (smooth.differentiableWithinAt (by simp)).hasDerivWithinAt
  rw [← iteratedDerivWithin_one, coeff, Stationary.edgeCoefficient_one h] at D
  have e := sub_pos.mpr h
  have H := (HasDerivWithinAt.comp (0:ℝ) (h := fun x : ℝ => ((d:ℝ)-1)*x)
    (h₂ := fun x => 1-radial d (μ d) (1-x))
    (h₂' := ((d:ℝ)-1)/d) (s' := Ici 0) (by simpa [MatrixEdge.model] using D)
    ((hasDerivWithinAt_id 0 (Ici 0)).const_mul ((d:ℝ)-1))
    fun _ hx => mul_nonneg e.le hx).div_const (((d:ℝ)-1)^2)
  simp only [radialWindow, h.ne', ite_false, Real.toNNReal_coe]
  exact H.congr_deriv (by field_simp)

include E hd in
/-- Positive lower bound on any half-open band up to the outer circle. -/
theorem lower_from_window [∀ a, IsProbabilityMeasure (μ a)]
    (hw : ∀ a : ℝ≥0, 1 < (a:ℝ) → ModelEdge.Weak a (μ a))
    {l : ℝ} (hl : 0 < l) (hl' : l < 1) :
    ∃ c > 0, ∀ q ∈ Ico l 1, c ≤ deriv (radial d (μ d)) q := by
  let g := fun q => ((d:ℝ)-1)*t (d,distIn d q) 1
  have sub : Icc l 1 ⊆ Ioc (0:ℝ) 1 := fun _ h => ⟨hl.trans_le h.1,h.2⟩
  have ct : ContinuousOn g (Icc l 1) :=
    continuousOn_const.mul fun _ h =>
      (rescaled E hd 1 (sub h)).continuousWithinAt.mono sub
  obtain ⟨x,hx,lo⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hl'.le) ct
  refine ⟨g x, ?_, fun q hq => ?_⟩
  · rcases hx.2.eq_or_lt with rfl|lt
    · unfold g
      simp only [distIn, sub_self, zero_div, scaled_eq hw E hd, Slightly.scaled, Stationary.edgeCoefficient_one hd]
      have := sub_pos.mpr hd
      positivity
    have x0 := hl.trans_le hx.1
    exact interior_positive hd (hw d hd) ⟨x0,lt⟩
      (((smooth_from_window E hd).2 x (sub hx)).hasDerivAt (Ioc_mem_nhds x0 lt))
  · have D := (smooth_from_window E hd).2 q (sub (Ico_subset_Icc_self hq))
    rw [(D.hasDerivAt (Ioc_mem_nhds (hl.trans_le hq.1) hq.2)).deriv]
    exact lo (Ico_subset_Icc_self hq)

end SparseLaw.Slope
