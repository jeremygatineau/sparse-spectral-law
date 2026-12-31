module

public import SparseLaw.Flow.Insert

@[expose] public section


/-! Transfer of null sets, integrability and signed expectations from the cut
edge to the list at a typical root. The opposite direction is obtained by
reversing the edge and interchanging the lists. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Flow
variable {d : ℝ≥0} {f : Edge → ℝ}

/-- Almost sure edge identities hold simultaneously on the outgoing list. -/
lemma ae_cut {P : Edge → Prop} (h : ∀ᵐ e ∂edges d, P e) :
    ∀ᵐ w ∂roots d, ∀ i ∈ Finset.range w.1.1, P (cut w i) := by
  let s := toMeasurable (edges d) {e | ¬ P e}
  have ms : MeasurableSet s := measurableSet_toMeasurable _ _
  let g := s.indicator (fun _ => (1 : ℝ≥0∞))
  have mg : Measurable g := measurable_const.indicator ms
  have E : (∫⁻ w, incident g w ∂roots d) = 0 := by
    rw [lintegral_incident mg, lintegral_indicator ms, setLIntegral_one, show edges d s = 0 from
      (measure_toMeasurable _).trans (ae_iff.mp h), mul_zero]
  filter_upwards [(lintegral_eq_zero_iff (measurable_incident mg)).mp E] with w hw i hi
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (show 0 ≤ g (cut w j) from bot_le))).mp
    (show ∑ j ∈ Finset.range w.1.1, g (cut w j) = 0 from hw) i hi
  by_contra hn
  have hs : cut w i ∈ s := subset_toMeasurable _ _ hn
  simp [g, hs] at z

lemma nonneg_incident (hf : ∀ e, 0 ≤ f e) (w : Star) : 0 ≤ incident f w :=
  Finset.sum_nonneg fun _ _ => hf _

lemma incident_nonneg_integral (mf : Measurable f) (hf : ∀ e, 0 ≤ f e)
    (hi : Integrable f (edges d)) :
    Integrable (incident f) (roots d) ∧
    (∫ w, incident f w ∂roots d) = d * ∫ e, f e ∂edges d := by
  have m := (measurable_incident mf).aestronglyMeasurable (μ := roots d)
  have n := Filter.Eventually.of_forall (f := ae (roots d)) (nonneg_incident hf)
  have E : (∫⁻ w, ENNReal.ofReal (incident f w) ∂roots d) =
      ENNReal.ofReal d * ∫⁻ e, ENNReal.ofReal (f e) ∂edges d := by
    rw [← lintegral_incident mf.ennreal_ofReal]
    exact lintegral_congr fun w => ENNReal.ofReal_sum_of_nonneg (fun _ _ => hf _)
  constructor
  · refine ⟨m, (hasFiniteIntegral_iff_ofReal n).mpr ?_⟩
    rw [E]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((hasFiniteIntegral_iff_ofReal (.of_forall hf)).mp hi.2)
  rw [integral_eq_lintegral_of_nonneg_ae n m, E, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal d.coe_nonneg,
    integral_eq_lintegral_of_nonneg_ae (.of_forall hf) mf.aestronglyMeasurable]

/-- Signed Poisson insertion with the corresponding integrability statement. -/
theorem integral_incident (mf : Measurable f) (hi : Integrable f (edges d)) :
    Integrable (incident f) (roots d) ∧
    (∫ w, incident f w ∂roots d) = d * ∫ e, f e ∂edges d := by
  obtain ⟨ip, ep⟩ := incident_nonneg_integral (mf.max measurable_const)
    (fun _ => le_max_right _ 0) (hi.pos_part)
  obtain ⟨im, em⟩ := incident_nonneg_integral (mf.neg.max measurable_const)
    (fun _ => le_max_right _ 0) (hi.neg.pos_part)
  have h : incident f = fun w => incident (fun e => max (f e) 0) w -
      incident (fun e => max ((-f) e) 0) w := by
    funext w
    unfold incident
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by dsimp; grind
  rw [h]
  dsimp only
  refine ⟨ip.sub im, ?_⟩
  rw [integral_sub ip im, ep, em, ← mul_sub, ← integral_sub (hi.pos_part)
    (hi.neg.pos_part)]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun e => by simp only [Pi.neg_apply]; grind

end SparseLaw.Flow
