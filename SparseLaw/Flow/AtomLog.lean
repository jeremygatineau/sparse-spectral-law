module

public import SparseLaw.Flow.AtomCost

@[expose] public section


/-! At positive regularization the log messages are integrable. The difference
of the two log messages on an edge is unchanged by the cavity correction.
This allows us to discard an antisymmetric term by reversal. -/
open MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section
namespace SparseLaw.Flow
open Stationary Stationary.Tree

variable {d : ℝ≥0} {q η : ℝ} {x : Env → ℝ}

lemma Solution.full_pos (S : Solution d q η x) (he : 0 < η) :
    ∀ᵐ w ∂roots d, 0 < full d q η x w := by
  filter_upwards [S.inputs_ge] with w h
  have a := he.trans_le h.1
  have b := he.trans_le h.2
  exact div_pos b (add_pos S.hq (mul_pos a b))

lemma Solution.pos (S : Solution d q η x) (he : 0 < η) : ∀ᵐ u ∂poisson d, 0 < x u := by
  rw [← (pack_preserving d).map_eq]
  exact ae_map_iff measurable_pack.aemeasurable (measurableSet_lt measurable_const S.meas) |>.mpr
    ((S.eqn.and (S.full_pos he)).mono fun _ h => h.1.symm ▸ h.2)

lemma Solution.occ_pos (S : Solution d q η x) (he : 0 < η) :
    ∀ᵐ e ∂edges d, 0 < occ d x e := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (S.pos he),
    Measure.quasiMeasurePreserving_snd.ae (S.pos he)] with e hu hv
  exact div_pos (mul_pos hu hv) (add_pos S.hd (mul_pos hu hv))

lemma log_int (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) :
    Integrable (fun u => log (stationary d q η u)) (poisson d) := by
  let p := inputs d q η
  have L := inputs_law hd hq he
  have i : Integrable p.U (poisson d) := L.copies.integrable_iff.mpr (L.moments hd hq he).one.int
  have m := (stationary_spec hd hq he).1
  refine ((i.add (integrable_const (q / η + 1 / η))).mono' m.log.aestronglyMeasurable ?_)
  filter_upwards [stationary_eq hd hq he, L.toStep.ge L.nonneg, L.bounded hq he] with u e g b
  rw [e, Real.norm_eq_abs]
  change |log (p.X q u)| ≤ p.U u + (q / η + 1 / η)
  have hu : 0 < p.U u := he.trans_le g.1
  have hv : 0 < p.V u := he.trans_le g.2
  have hx : 0 < p.X q u := div_pos hv (add_pos hq (mul_pos hu hv))
  have h := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv, show (p.X q u)⁻¹ = p.U u + q / p.V u by unfold Inputs.X; field_simp; ring] at h
  have a := div_le_div_of_nonneg_left hq.le he (show η ≤ p.V u from g.2)
  change p.X q u ≤ 1 / η at b
  exact abs_le.mpr ⟨by linarith [one_div_pos.mpr he],
    by linarith [log_le_sub_one_of_pos hx, div_pos hq he]⟩

/-- The log ratio of the two messages on an edge. It changes sign under reversal. -/
def logRatio (x : Env → ℝ) (e : Edge) := log (x e.2) - log (x e.1)

lemma Solution.log_edge (S : Solution d q η x) (he : 0 < η) :
    ∀ᵐ e ∂edges d, log (occ d x e * (1-occ d x e)) =
      2 * log (endpoint d x e) + logRatio x e - log d := by
  filter_upwards [S.product, S.occ_mem, Measure.quasiMeasurePreserving_fst.ae (S.pos he),
    Measure.quasiMeasurePreserving_snd.ae (S.pos he)] with e E h hu hv
  have k := sub_pos.mpr h.2
  rw [E, log_div _ S.hd.ne']
  · unfold endpoint logRatio
    rw [occ_swap, Prod.fst_swap, log_mul (mul_pos hu k).ne' (mul_pos hv k).ne',
      log_mul hu.ne' k.ne', log_mul hv.ne' k.ne']
    ring
  · unfold endpoint
    rw [occ_swap]
    exact (mul_pos (mul_pos hu k) (mul_pos hv k)).ne'

/-- The regularized weights are symmetric, so the log ratio has mean zero against them. -/
lemma Solution.logRatio_zero (S : Solution d q η x)
    (i : Integrable (fun u => log (x u)) (poisson d)) :
    Integrable (incident fun e => occ d x e * logRatio x e) (roots d) ∧
    (∫ w, incident (fun e => occ d x e * logRatio x e) w ∂roots d) = 0 := by
  have m : Measurable fun e => occ d x e * logRatio x e := by
    have := S.meas
    unfold logRatio; fun_prop
  have j : Integrable (fun e => occ d x e * logRatio x e) (edges d) :=
    ((i.comp_snd (poisson d)).sub (i.comp_fst (poisson d))).bdd_mul (c := 1)
      (measurable_occ S.meas).aestronglyMeasurable
      (S.occ_mem.mono fun _ h => by rw [Real.norm_of_nonneg h.1]; exact h.2.le)
  obtain ⟨k,E⟩ := integral_incident m j
  have H := swap_integral (μ := poisson d) fun e => occ d x e * logRatio x e
  simp only [occ_swap, show ∀ e, logRatio x e.swap = -logRatio x e from fun e => (neg_sub _ _).symm,
    mul_neg, integral_neg] at H
  exact ⟨k, by rw [E, show (∫ e, occ d x e * logRatio x e ∂edges d) = 0 by unfold edges; linarith,
    mul_zero]⟩

end SparseLaw.Flow
