module

public import SparseLaw.Flow.RandomField
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The regularized field maximizes the potential

At the root the entropy lies below its tangent at the regularized row. The two
corrections on the diagonal cancel when the column is added. The remaining terms
are transports of the log ratio of the two cut messages, so their means cancel. -/
open MeasureTheory Real Finset
open scoped NNReal
noncomputable section
namespace SparseLaw.Flow
open Stationary Stationary.Tree

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {d : ℝ≥0} {q η : ℝ} {x : Env → ℝ} {W : Ω → Star} {s a b : Ω → ℝ} {f g : Ω → ℕ → ℝ}

/-- The regularized weights form a field with monomers η times the full messages. -/
theorem Solution.isField (S : Solution d q η x) (he : 0 < η) :
    IsField d (diag d q η x) (fun w => η * full d q η x w) (fun w => η * full d q η x w.swap)
      (occ d x) := by
  have mz := (measurable_const (a := η)).mul (measurable_full S.meas (d := d) (q := q) (η := η))
  have M := S.monomer he
  refine ⟨measurable_diag S.meas, mz, mz.comp measurable_swap, measurable_occ S.meas, ?_,
    S.occ_mem.mono fun _ h => ⟨h.1, h.2.le⟩, S.budget, ?_⟩
  · filter_upwards [S.diag_mem, M, (swap_roots d).quasiMeasurePreserving.ae M] with w h k l
      using ⟨h.1.le, k.1, l.1⟩
  · filter_upwards [S.budgets] with w h using h.2

/-- The value of the row of the regularized field. -/
def rowMax (d : ℝ≥0) (q η : ℝ) (x : Env → ℝ) (w : Star) :=
  rowValue d q η w.1.1 (diag d q η x w) (η * full d q η x w) (fun i => occ d x (cut w i))

/-- The tangent inequality at the regularized row, for all competing rows at once. -/
lemma Solution.row_value (S : Solution d q η x) (he : 0 < η) :
    ∀ᵐ w ∂roots d, ∀ (s a : ℝ) (f : ℕ → ℝ), 0 ≤ s → 0 ≤ a → (∀ i ∈ range w.1.1, 0 ≤ f i) →
      s + a + ∑ i ∈ range w.1.1, f i = 1 →
      rowValue d q η w.1.1 s a f +
        (s-diag d q η x w)*(log (full d q η x w.swap)-log (full d q η x w)) +
        (weighted w f (logRatio x) - incident (fun e => occ d x e * logRatio x e) w) ≤ rowMax d q η x w := by
  filter_upwards [S.diag_mem, S.budget, S.diag_product, S.full_pos he,
    (swap_roots d).quasiMeasurePreserving.ae (S.full_pos he), S.cavity,
    ae_cut (S.occ_pos he), ae_cut (S.log_edge he)] with w hr hp ep hu hv hc ho hl
  intro s a f hs ha hf e
  have H := row_tangent (p := fun i => occ d x (cut w i)) hr.1 (mul_pos he hu) ho hp hs ha hf e
  have E : (∑ i ∈ range w.1.1, (f i - occ d x (cut w i))*Slightly.slope (occ d x (cut w i))) =
      (∑ i ∈ range w.1.1, f i - incident (occ d x) w)*(2*log (full d q η x w) - log d) +
      (weighted w f (logRatio x) - incident (fun e => occ d x e * logRatio x e) w) := by
    unfold incident weighted
    rw [← sum_sub_distrib, ← sum_sub_distrib, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [Slightly.slope, hl i hi, ← (hc i hi).1]
    ring
  rw [E, Slightly.slope, ep, log_mul (mul_pos S.hq hu).ne' hv.ne', log_mul S.hq.ne' hu.ne',
    log_mul he.ne' hu.ne'] at H
  unfold rowMax rowValue
  change _ ≤ _ - incident (occ d x) w * log d + _
  linear_combination H + 2*log (full d q η x w)*(hp-e)

lemma Solution.int_rowMax (S : Solution d q η x) (he : 0 < η) :
    Integrable (rowMax d q η x) (roots d) :=
  ((S.isField he).random.integrable q η).1

/-- The regularized field has the same mean value in the row and in the column. -/
lemma Solution.value_eq (S : Solution d q η x) (he : 0 < η) :
    fieldValue d q η (diag d q η x) (fun w => η * full d q η x w)
      (fun w => η * full d q η x w.swap) (occ d x) = ∫ w, rowMax d q η x w ∂roots d := by
  have i := S.int_rowMax he
  have e : (∫ w, rowMax d q η x w + rowMax d q η x w.swap ∂roots d) =
      2*∫ w, rowMax d q η x w ∂roots d := by
    have j : Integrable (fun w => rowMax d q η x w.swap) (roots d) :=
      (swap_roots d).integrable_comp_of_integrable i
    rw [integral_add i j, swap_integral, two_mul]
  unfold fieldValue potential
  simp only [id_eq, occ_swap]
  rw [div_eq_iff two_ne_zero, mul_comm, ← e]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [rowMax, diag_swap, Prod.fst_swap]

omit [IsProbabilityMeasure ρ] in
private lemma RandomField.weighted_int (F : RandomField d ρ W s a b f g) {h : Edge → ℝ}
    (mh : Measurable h) (ih : Integrable h (edges d)) :
    Integrable (fun ω => weighted (W ω) (f ω) h) ρ ∧
    Integrable (fun ω => weighted (W ω).swap (g ω) (h ∘ Prod.swap)) ρ := by
  have key {V : Ω → Star} {k : Ω → ℕ → ℝ} {t c : Ω → ℝ} (L : MeasurePreserving V ρ (roots d))
      (mk : ∀ i, Measurable fun ω => k ω i) (ht : ∀ᵐ ω ∂ρ, 0 ≤ t ω + c ω)
      (o : ∀ᵐ ω ∂ρ, (∀ i ∈ range (V ω).1.1, 0 ≤ k ω i) ∧
        t ω + c ω + ∑ i ∈ range (V ω).1.1, k ω i = 1)
      {h : Edge → ℝ} (mh : Measurable h) (ih : Integrable h (edges d)) :
      Integrable (fun ω => weighted (V ω) (k ω) h) ρ := by
    have m : Measurable (fun p : ℕ × Ω => ∑ i ∈ range p.1, k p.2 i * h (cut (V p.2) i)) :=
      measurable_from_prod_countable_right fun n =>
        Finset.measurable_fun_sum (f := fun i ω => k ω i * h (cut (V ω) i)) (range n) fun i _ =>
          (mk i).mul (mh.comp ((measurable_cut i).comp L.measurable))
    refine (L.integrable_comp_of_integrable (integral_incident mh.norm ih.norm).1).mono'
      (m.comp (L.measurable.fst.fst.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards [ht, o] with ω p ⟨n,e⟩
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_mul, Real.norm_of_nonneg (n i hi)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [single_le_sum n hi])
  exact ⟨key F.law F.mf (F.nn.mono fun _ h => add_nonneg h.1 h.2.1) F.out mh ih,
    key ((swap_roots d).comp F.law) F.mg (F.nn.mono fun _ h => add_nonneg h.1 h.2.2) F.into
      (mh.comp measurable_swap) ((swap_edges d).integrable_comp_of_integrable ih)⟩

omit [IsProbabilityMeasure ρ] in
private lemma mean_le {A O I U V : Ω → ℝ} {c : ℝ} (iA : Integrable A ρ) (iO : Integrable O ρ)
    (iI : Integrable I ρ) (iU : Integrable U ρ) (iV : Integrable V ρ)
    (e : (∫ ω, O ω ∂ρ) = ∫ ω, I ω ∂ρ) (u : (∫ ω, U ω ∂ρ) = c) (v : (∫ ω, V ω ∂ρ) = c)
    (H : ∀ᵐ ω ∂ρ, A ω + (O ω - I ω) ≤ U ω + V ω) : (∫ ω, A ω ∂ρ) ≤ c + c := by
  have m := integral_mono_ae (iA.add (iO.sub iI)) (iU.add iV) H
  simp only [Pi.add_apply, Pi.sub_apply] at m
  have k : Integrable (fun ω => O ω - I ω) ρ := iO.sub iI
  rwa [integral_add iA k, integral_sub iO iI, e, sub_self, add_zero,
    integral_add iU iV, u, v] at m

/-- **The regularized field maximizes the potential**, among random fields that
satisfy the transport identity and hence among all measurable edge rules. -/
theorem RandomField.potential_le (F : RandomField d ρ W s a b f g) (hd : 0 < (d:ℝ))
    (hq : 0 < q) (he : 0 < η) :
    potential d q η ρ W s a b f g ≤
      fieldValue d q η (diag d q η (stationary d q η))
        (fun w => η * full d q η (stationary d q η) w)
        (fun w => η * full d q η (stationary d q η) w.swap) (occ d (stationary d q η)) := by
  let x := stationary d q η
  have S : Solution d q η x := stationary_solution hd hq he
  have i : Integrable (fun u => log (x u)) (poisson d) := log_int hd hq he
  let h := logRatio x
  have mh : Measurable h := (S.meas.log.comp measurable_snd).sub (S.meas.log.comp measurable_fst)
  have ih : Integrable h (edges d) := (i.comp_snd _).sub (i.comp_fst _)
  obtain ⟨io,ii⟩ := F.weighted_int mh ih
  have eq := F.transport h mh ih
  obtain ⟨jr,jc⟩ := F.integrable q η
  let R := fun w => rowMax d q η x w + incident (fun e => occ d x e * logRatio x e) w
  obtain ⟨id',zd⟩ := S.logRatio_zero i
  have iR : Integrable R (roots d) := (S.int_rowMax he).add id'
  have law' := (swap_roots d).comp F.law
  have H : ∀ᵐ ω ∂ρ, (rowValue d q η (W ω).1.1 (s ω) (a ω) (f ω) +
      rowValue d q η (W ω).2.1 (s ω) (b ω) (g ω)) + (weighted (W ω) (f ω) h -
      weighted (W ω).swap (g ω) (h ∘ Prod.swap)) ≤ R (W ω) + R (W ω).swap := by
    have row := S.row_value he
    filter_upwards [F.law.quasiMeasurePreserving.ae row, law'.quasiMeasurePreserving.ae row,
      F.nn, F.out, F.into] with ω l r n u v
    have l := l _ _ (f ω) n.1 n.2.1 u.1 u.2
    have r := r _ _ (g ω) n.1 n.2.2 v.1 v.2
    have neg : weighted (W ω).swap (g ω) (h ∘ Prod.swap) = -weighted (W ω).swap (g ω) h := by
      unfold weighted h logRatio
      simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, ← sum_neg_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [neg]
    simp only [Function.comp_apply, Prod.swap_swap, diag_swap, Prod.fst_swap] at r
    unfold R h
    linarith
  have avg {V : Ω → Star} (l : MeasurePreserving V ρ (roots d)) :
      (∫ ω, R (V ω) ∂ρ) = ∫ w, rowMax d q η x w ∂roots d := by
    have e : (∫ w, R w ∂roots d) = ∫ w, rowMax d q η x w ∂roots d := by
      unfold R; rw [integral_add (S.int_rowMax he) id', zd, add_zero]
    rw [← e]
    rw [← l.map_eq] at iR ⊢
    exact (integral_map l.measurable.aemeasurable iR.aestronglyMeasurable).symm
  have m := mean_le (jr.add jc) io ii (F.law.integrable_comp_of_integrable iR)
    (law'.integrable_comp_of_integrable iR) eq (avg F.law) (avg law') H
  change _ ≤ fieldValue d q η (diag d q η x) _ _ _
  rw [S.value_eq he]
  unfold potential
  rw [div_le_iff₀ two_pos, mul_two]
  exact m

end SparseLaw.Flow
