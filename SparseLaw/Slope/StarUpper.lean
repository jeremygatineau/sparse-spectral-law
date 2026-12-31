module

public import SparseLaw.Slope.StarLoss

@[expose] public section


/-! # Mean comparison on the single star, at positive width -/
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.StarBound
open Stationary Stationary.Tree Flow Stars Shared
local notation "E" => ENNReal.ofReal

def meanLoss (d : ℝ≥0) (q : Fin 2 → Price) (v : ℝ) (P : Measure Mark) :=
  ∫⁻ z, E (cost d q (v,z)) ∂three P

variable {d : ℝ≥0} {v : ℝ} (hd : 0 < (d:ℝ)) (q : Fin 2 → Price) (hv : 0 < v)

private lemma list_nn {x : Env → ℝ} (h : ∀ᵐ z ∂poisson d, 0 ≤ x z) (i : ℕ) :
    ∀ᵐ z ∂sides d, 0 ≤ x (z.2 i) := by
  have R : MeasurePreserving (fun z : ℕ → Env => z i) (lists d) (poisson d) :=
    ⟨measurable_pi_apply i,infinitePi_eval _ i⟩
  exact Measure.quasiMeasurePreserving_snd.ae (R.quasiMeasurePreserving.ae h)

include hd hv in
private lemma point_eq (i : Fin 2) : ∀ᵐ w ∂roots d, w ∈ showCounts →
    point d (q i) v (stationary d (q i) v) w =
      rowAt d q i (v,read (messageAt d q v) w) := by
  have S := stationary_solution hd (q i).2.1 hv
  filter_upwards [point_row S,Measure.quasiMeasurePreserving_fst.ae (list_nn S.nn 0),
    Measure.quasiMeasurePreserving_fst.ae (list_nn S.nn 1),
    Measure.quasiMeasurePreserving_snd.ae (list_nn S.nn 0)] with w j h k l a
  rw [j a.1.1 a.2.1]
  simp only [rowAt,read,messageAt,max_eq_right h,max_eq_right k,max_eq_right l,max_eq_right hv.le]
  rfl

include hd hv in
theorem positive_width :
    weight d * meanLoss d q v (joint d q v) ≤ E ((regularized d (q 0) v -
      regularized d (q 1) v)*log ((q 0:ℝ)/(q 1:ℝ))) := by
  let D := Flow.comparison d (q 0) (q 1) v (stationary d (q 0) v) (stationary d (q 1) v)
  have S := stationary_solution hd (q 0).2.1 hv
  have T := stationary_solution hd (q 1).2.1 hv
  have H := comparison_lower S T hv
  have i := (comparison_mean S T (log_int hd (q 0).2.1 hv) (log_int hd (q 1).2.1 hv)).1
  let f := messageAt d q v
  have m := message_meas q hd hv
  have j : Measurable (fun z => E (cost d q (v,z))) :=
    ((cost_meas hd q).comp measurable_prodMk_left).ennreal_ofReal
  have e : weight d * meanLoss d q v (joint d q v) =
      ∫⁻ w in showCounts, E (cost d q (v,read f w)) ∂roots d := by
    rw [← lintegral_map j (mread m),readings m,lintegral_smul_measure]
    rfl
  rw [e,← comparison_mean_eq hd (q 0).2.1 (q 1).2.1 hv,ofReal_integral_eq_lintegral_ofReal i
    (H.mono fun _ h => h.1)]
  refine le_trans ?_ (lintegral_mono_set (μ := roots d) (subset_univ showCounts) (f := fun w => E (D w))
    |>.trans_eq (by rw [Measure.restrict_univ]))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem counts_meas,ae_restrict_of_ae H,ae_restrict_of_ae (point_eq hd q hv 0),
    ae_restrict_of_ae (point_eq hd q hv 1)] with w a h k l
  obtain ⟨b,c,j⟩ := h.2 a.1.1
  rw [k a] at b j
  rw [l a] at c j
  exact ENNReal.ofReal_le_ofReal ((loss_eq b c).le.trans j)

end SparseLaw.Slope.Survival.StarBound
