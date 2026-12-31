module

public import SparseLaw.Slope.PoissonOscillation

@[expose] public section


/-! # Differentiation in a probability segment without a bounded primitive -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open Weak Inward Inward.Oscillation
variable (L : Lists) (U V : LogProb) {t u : ℝ} {H : Sums → ℝ} {g : ℝ → ℝ}
  (h : Oscillation L.d H g)
  (m : ∀ P : LogProb, Integrable H (L.atLaw P).pair)
include h m

lemma full_change (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    (∫ z, H z ∂(L.along U V u).pair) - (∫ z, H z ∂(L.along U V t).pair) =
      (u-t)*(L.d*L.s)*(∫ z, Inward.step L.d H (U.pair V) z ∂L.meanPair U V t u) := by
  have a (x : ℝ) : Tendsto (fun n => ∫ z, trunc H n z ∂(L.along U V x).pair) atTop
      (𝓝 (∫ z, H z ∂(L.along U V x).pair)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => (h.meas_cut n).aestronglyMeasurable)
      (m (U.blend V x)).norm (fun n => ?_) ?_
    · filter_upwards [(L.along U V x).pair_nn] with z j
      simpa [trunc,pos_eq j.1 j.2,clip,Real.norm_eq_abs] using clip_lip n (H z) 0
    filter_upwards [(L.along U V x).pair_nn] with z j
    simp only [trunc,Function.comp_apply,pos_eq j.1 j.2]
    exact clip_limit _
  have b : Tendsto (fun n => ∫ z, Inward.step L.d (trunc H n) (U.pair V) z ∂L.meanPair U V t u)
      atTop (𝓝 (∫ z, Inward.step L.d H (U.pair V) z ∂L.meanPair U V t u)) :=
    tendsto_integral_of_dominated_convergence (fun _ => fee g U V)
      (fun n => (Inward.step_meas _ _ (h.meas_cut n)).aestronglyMeasurable)
      (integrable_const _) (fun n => (L.meanPair_nn U V t u).mono fun _ j =>
        (h.cut_bound n).step_le j.1 j.2 U V)
      ((L.meanPair_nn U V t u).mono fun _ j => h.step_limit j.1 j.2 U V)
  exact tendsto_nhds_unique ((a u).sub (a t)) ((b.const_mul ((u-t)*(L.d*L.s))).congr
    fun n => (L.deletion U V ht hu (fun _ => clip_le n _) (h.meas_cut n)).symm)

theorem full_deriv (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun x => ∫ z, H z ∂(L.along U V x).pair)
      (L.d*L.s*(∫ z, Inward.step L.d H (U.pair V) z ∂(L.along U V t).pair)) (Icc 0 1) t := by
  let G := Inward.step L.d H (U.pair V)
  have e {μ : Measure Sums} (a : ∀ᵐ z ∂μ, 0 ≤ z.1 ∧ 0 ≤ z.2) :
      (∫ z, (G ∘ positivePart) z ∂μ) = ∫ z, G z ∂μ := by
    apply integral_congr_ae
    filter_upwards [a] with z j
    rw [Function.comp_apply,pos_eq j.1 j.2]
  have c : Tendsto (fun u => ∫ z, G z ∂L.meanPair U V t u) (𝓝[Icc (0:ℝ) 1] t)
      (𝓝 (∫ z, G z ∂(L.along U V t).pair)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have j : Tendsto (fun u => (L.d:ℝ)*(L.s*|u-t| *(4*fee g U V))) (𝓝 t) (𝓝 0) :=
      by simpa using ((((tendsto_id (α := ℝ) (x := 𝓝 t)).sub_const t).abs.const_mul L.s).mul_const
        (4*fee g U V)).const_mul (L.d:ℝ)
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (j.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with u hu
    have v := L.nearby_mean U V ht hu (fun z =>
      h.step_le (z := positivePart z) (le_max_left _ _) (le_max_left _ _) U V)
      (h.step_measurable U V)
    erw [e (L.meanPair_nn U V t u),e (L.along U V t).pair_nn] at v
    exact v
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine ((c.const_mul (L.d*L.s)).mono_left (nhdsWithin_mono _ sdiff_subset)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u j
  rw [slope_def_field,L.full_change U V h m ht j.1]
  have z : u-t ≠ 0 := sub_ne_zero.mpr j.2
  unfold G
  field_simp

end SparseLaw.Slope.LogInsert.Lists
