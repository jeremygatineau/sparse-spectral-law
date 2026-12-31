module

public import SparseLaw.Tools.RectSlopes
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section


/-! # Joint regularity from rectangular divided differences

The two coordinate increments telescope. Bound each secant against the
partial derivative at the base point by the second divided differences,
including a mixed one for the change in the other coordinate.
-/
open Filter Topology Set Asymptotics
open scoped ContDiff
noncomputable section
namespace SparseLaw.RectSlopes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → ℝ → E} {A B : Set ℝ} {C : ℝ} {k : ℕ}

private def dx (A : Set ℝ) (f : ℝ → ℝ → E) (x y : ℝ) := derivWithin (fun t => f t y) A x

private lemma increment (h : RectSlopes C (k+2) A B f) (ha : UniqueDiffOn ℝ A)
    {x y u v : ℝ} (hx : x ∈ A) (hy : y ∈ B) (hu : u ∈ A) (hv : v ∈ B) :
    ‖f u v - f x v - (u-x) • dx A f x y‖ ≤
      ‖u-x‖ * (C.toNNReal * (dist u x + dist v y)) := by
  rcases eq_or_ne u x with rfl|ne
  · simp
  have := accPt_principal_iff_nhdsWithin.mp (ha x hx).accPt
  let q := fun t y => slope (fun z => f z y) x t
  have L : Tendsto (fun t => q t y) (𝓝[A \ {x}] x) (𝓝 (dx A f x y)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp (h.partial_x ha hx hy)
  have N : Tendsto id (𝓝[A \ {x}] x) (𝓝 x) := nhdsWithin_le_nhds
  have M : dist (q u v) (dx A f x y) ≤ C.toNNReal * (dist u x + dist v y) := by
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.dist L)
      (((tendsto_const_nhds.dist N).add_const (dist v y)).const_mul (C.toNNReal:ℝ))
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [mul_add]
    exact (dist_triangle _ (q t v) _).trans (add_le_add
      (((h.2.1 x hx).lip hv).dist_le_mul _ ⟨hu,ne⟩ _ ht)
      (((h.2.1 x hx).swap.lip ht).dist_le_mul _ hv _ hy))
  have e : (u-x) • q u v = f u v - f x v := sub_smul_slope (fun t => f t v) x u
  rw [← e,← smul_sub,norm_smul]
  rw [dist_eq_norm] at M
  exact mul_le_mul_of_nonneg_left M (norm_nonneg _)

private def total (A B : Set ℝ) (f : ℝ → ℝ → E) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (dx A f z.1 z.2) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (dx B (fun y x => f x y) z.2 z.1)

private lemma total_deriv (h : RectSlopes C (k+2) A B f)
    (ha : UniqueDiffOn ℝ A) (hb : UniqueDiffOn ℝ B) {z : ℝ × ℝ} (hz : z ∈ A ×ˢ B) :
    HasFDerivWithinAt (fun p : ℝ × ℝ => f p.1 p.2) (total A B f z) (A ×ˢ B) z := by
  rw [hasFDerivWithinAt_iff_isLittleO]
  have T : Tendsto (fun p => p-z) (𝓝[A ×ˢ B] z) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[A ×ˢ B] z) (𝓝 z) from nhdsWithin_le_nhds).sub_const z
  refine IsBigO.trans_isLittleO (IsBigO.of_bound (3*(C.toNNReal:ℝ)) ?_)
    ((isLittleO_norm_pow_id (by decide : 1 < 2)).comp_tendsto T)
  filter_upwards [self_mem_nhdsWithin] with p hp
  let r := ‖p-z‖
  have r0 : 0 ≤ r := norm_nonneg _
  have l : ‖p.1-z.1‖ ≤ r := by unfold r; rw [Prod.norm_def]; exact le_max_left _ _
  have m : ‖p.2-z.2‖ ≤ r := by unfold r; rw [Prod.norm_def]; exact le_max_right _ _
  have a := h.increment ha hz.1 hz.2 hp.1 hp.2
  have b := h.swap.increment hb hz.2 hz.1 hp.2 hz.1
  rw [dist_self,add_zero,dist_eq_norm] at b
  rw [dist_eq_norm,dist_eq_norm] at a
  simp only [Function.comp_apply,Real.norm_of_nonneg (sq_nonneg _),total,
    add_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd',Prod.fst_sub,Prod.snd_sub]
  have A' : ‖p.1-z.1‖ * (C.toNNReal * (‖p.1-z.1‖ + ‖p.2-z.2‖)) ≤
      r * (C.toNNReal * (r+r)) := by gcongr
  have B' : ‖p.2-z.2‖ * (C.toNNReal * ‖p.2-z.2‖) ≤ r * (C.toNNReal * r) := by gcongr
  have E := (norm_add_le _ _).trans (add_le_add (a.trans A') (b.trans B'))
  rw [show r * (C.toNNReal * (r+r)) + r * (C.toNNReal * r) =
      3*(C.toNNReal:ℝ)*r^2 by ring] at E
  convert E using 2
  abel


/-- Joint smoothness on a rectangle with unique derivatives in each factor. -/
theorem smooth (h : RectSlopes C (k+2) A B f) (hc : 0 ≤ C)
    (ha : UniqueDiffOn ℝ A) (hb : UniqueDiffOn ℝ B) :
    ContDiffOn ℝ k (fun z : ℝ × ℝ => f z.1 z.2) (A ×ˢ B) := by
  induction k generalizing A B f C with
  | zero =>
    exact contDiffOn_zero.mpr fun _ hz => (h.total_deriv ha hb hz).continuousWithinAt
  | succ k ih =>
    have L := h.deriv (g := dx A f) hc ha (fun _ hx _ hy => h.partial_x ha hx hy)
    have R := h.swap.deriv (g := dx B (fun y x => f x y)) hc hb
      (fun _ hy _ hx => h.swap.partial_x hb hy hx)
    have l := ih L (by positivity) ha hb
    have r := ih R.swap (by positivity) ha hb
    have D : ContDiffOn ℝ k (total A B f) (A ×ˢ B) :=
      ((((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) E)
        (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.comp_contDiffOn l).add
        (((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) E)
        (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.comp_contDiffOn r))
    push_cast
    refine (contDiffOn_succ_iff_fderivWithin (ha.prod hb)).mpr
      ⟨fun _ hz => (h.total_deriv ha hb hz).differentiableWithinAt, by simp, ?_⟩
    exact D.congr fun z hz => (h.total_deriv ha hb hz).fderivWithin ((ha.prod hb) z hz)

end SparseLaw.RectSlopes
