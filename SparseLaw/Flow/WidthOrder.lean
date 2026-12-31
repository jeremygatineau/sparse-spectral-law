module

public import SparseLaw.Flow.Maximal
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Two consequences of maximality

Test the field at one price and width in the functional at another, exchange the
roles and add. The entropies and the common edge price cancel. This orders the
radial function at two different widths (`width_order`). A flow without monomers
as competitor gives the slope inequality (`RandomField.slope`). -/
open MeasureTheory Real Finset
open scoped NNReal
noncomputable section
namespace SparseLaw.Flow
open Stationary Stationary.Tree

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {d : ℝ≥0} {q r η θ : ℝ} {W : Ω → Star} {s a b : Ω → ℝ} {f g : Ω → ℕ → ℝ}

lemma RandomField.integrable_masses (F : RandomField d ρ W s a b f g) :
    Integrable s ρ ∧ Integrable a ρ ∧ Integrable b ρ := by
  have u {t : Ω → ℝ} (m : Measurable t) (h : ∀ᵐ ω ∂ρ, 0 ≤ t ω ∧ t ω ≤ 1) : Integrable t ρ :=
    .of_bound m.aestronglyMeasurable 1 (h.mono fun _ h => by rw [Real.norm_of_nonneg h.1]; exact h.2)
  refine ⟨u F.ms ?_, u F.ma ?_, u F.mb ?_⟩ <;>
    filter_upwards [F.nn, F.out, F.into] with ω n o i <;>
    constructor <;> linarith [n.1, n.2.1, n.2.2, sum_nonneg o.1, sum_nonneg i.1]

/-- Changing the two prices changes the value of a field linearly. -/
lemma RandomField.potential_sub (F : RandomField d ρ W s a b f g) (q η r θ : ℝ) :
    potential d q η ρ W s a b f g - potential d r θ ρ W s a b f g =
      (∫ ω, s ω ∂ρ)*(log q-log r) +
        ((∫ ω, a ω ∂ρ) + ∫ ω, b ω ∂ρ)*(log η-log θ) := by
  obtain ⟨i,i'⟩ := F.integrable q η
  obtain ⟨j,j'⟩ := F.integrable r θ
  obtain ⟨u,v,w⟩ := F.integrable_masses
  have k : Integrable (fun ω => a ω + b ω) ρ := v.add w
  unfold potential
  rw [← sub_div, ← integral_sub (i.fun_add i') (j.fun_add j'), ← integral_div, ← integral_add v w,
    ← integral_mul_const, ← integral_mul_const, ← integral_add (u.mul_const _) (k.mul_const _)]
  exact integral_congr_ae (.of_forall fun ω => by simp only [rowValue]; ring)

/-- The mean full message is the mean stationary message. -/
lemma mean_full (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) :
    (∫ w, full d q η (stationary d q η) w ∂roots d) = ∫ u, stationary d q η u ∂poisson d := by
  have S := stationary_solution hd hq he
  rw [← (pack_preserving d).map_eq,
    integral_map measurable_pack.aemeasurable S.meas.aestronglyMeasurable]
  exact integral_congr_ae (S.eqn.mono fun _ h => h.symm)

/-- **Two prices and two widths.** Let F be the regularized radial function and m
the mean stationary message. Then the changes of F and of η m are ordered with the
changes of the logarithms of q and η. -/
theorem width_order (hd : 0 < (d:ℝ)) (hq : 0 < q) (hr : 0 < r) (he : 0 < η) (ht : 0 < θ) :
    0 ≤ (regularized d q η - regularized d r θ)*log (q/r) +
      2*(η*(∫ u, stationary d q η u ∂poisson d) - θ*∫ u, stationary d r θ u ∂poisson d)*
        log (η/θ) := by
  have X := ((stationary_solution hd hq he).isField he).random
  have Y := ((stationary_solution hd hr ht).isField ht).random
  have a := X.potential_le hd hr ht
  have b := Y.potential_le hd hq he
  have a' := X.potential_sub q η r θ
  have b' := Y.potential_sub q η r θ
  have sw {q η : ℝ} : (∫ w, η * full d q η (stationary d q η) w.swap ∂roots d) =
      ∫ w, η * full d q η (stationary d q η) w ∂roots d :=
    swap_integral (μ := sides d) fun w => η * full d q η (stationary d q η) w
  rw [integral_diag hd hq he, sw, integral_const_mul, mean_full hd hq he] at a'
  rw [integral_diag hd hr ht, sw, integral_const_mul, mean_full hd hr ht] at b'
  rw [log_div hq.ne' hr.ne', log_div he.ne' ht.ne']
  unfold fieldValue at a b
  linarith

/-- **The variational principle.** Among all measurable edge rules with monomers the
regularized field attains the largest value. -/
theorem greatest_value (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) :
    IsGreatest {v : ℝ | ∃ s a b u, IsField d s a b u ∧ fieldValue d q η s a b u = v}
      (fieldValue d q η (diag d q η (stationary d q η))
        (fun w => η * full d q η (stationary d q η) w)
        (fun w => η * full d q η (stationary d q η) w.swap) (occ d (stationary d q η))) := by
  refine ⟨⟨_,_,_,_,(stationary_solution hd hq he).isField he,rfl⟩, ?_⟩
  rintro _ ⟨s,a,b,u,F,rfl⟩
  exact F.random.potential_le hd hq he

omit [IsProbabilityMeasure ρ] in
/-- A random flow is a random field without monomers. -/
lemma RandomFlow.field {P : Ω → ℝ} (F : RandomFlow d ρ W P f g) :
    RandomField d ρ W (fun ω => 1 - P ω) (fun _ => 0) (fun _ => 0) f g where
  law := F.law
  ms := measurable_const.sub F.mp
  ma := measurable_const
  mb := measurable_const
  mf := F.mf
  mg := F.mg
  nn := F.cap.mono fun _ h => ⟨sub_nonneg.2 h, le_rfl, le_rfl⟩
  out := F.out.mono fun _ h => ⟨h.1, by rw [h.2]; ring⟩
  into := F.into.mono fun _ h => ⟨h.1, by rw [h.2]; ring⟩
  transport := F.transport

/-- The slope inequality for random fields without monomers. -/
theorem RandomField.slope (F : RandomField d ρ W s (fun _ => 0) (fun _ => 0) f g)
    (hd : 1 ≤ (d:ℝ)) (hq : 0 < q) (he : 0 < η) :
    ((∫ ω, s ω ∂ρ) - regularized d q η)*log q +
      (-2)*(∫ w, η*full d q η (stationary d q η) w ∂roots d)*log η ≤ d+3+log d := by
  have hd₀ := zero_lt_one.trans_le hd
  have ld := log_nonneg hd
  have S := stationary_solution hd₀ hq he
  obtain ⟨is,-,-⟩ := F.integrable_masses
  obtain ⟨i,j⟩ := F.integrable q η
  obtain ⟨ir,ia,-⟩ := (S.isField he).random.integrable_masses
  have lo : (∫ ω, s ω ∂ρ)*log q - log d ≤ potential d q η ρ W s (fun _ => 0) (fun _ => 0) f g := by
    have m := integral_mono_ae ((is.mul_const (2*log q)).sub (integrable_const (2*log d)))
      (i.add j) (by
        filter_upwards [F.nn, F.out, F.into] with ω n o k
        have A := rowEntropy_nonneg n.1 n.2.1 o.1 o.2
        have B := rowEntropy_nonneg n.1 n.2.2 k.1 k.2
        have A' := mul_le_mul_of_nonneg_right (show ∑ i ∈ range (W ω).1.1, f ω i ≤ 1 by
          linarith [n.1]) ld
        have B' := mul_le_mul_of_nonneg_right (show ∑ i ∈ range (W ω).2.1, g ω i ≤ 1 by
          linarith [n.1]) ld
        simp only [rowValue, Pi.sub_apply, Pi.add_apply]
        linarith)
    simp only [Pi.sub_apply, Pi.add_apply] at m
    rw [integral_sub (is.mul_const _) (integrable_const _), integral_mul_const, integral_const,
      probReal_univ, one_smul] at m
    unfold potential
    linarith
  have up := integral_mono_ae (S.int_rowMax he) ((((degree_mean d).1.add (integrable_const 3)).add
      (ir.mul_const (log q))).add (ia.mul_const (2*log η))) (by
    filter_upwards [S.diag_mem, S.monomer he, S.budget, ae_cut S.occ_mem] with w r m e o
    have A := rowEntropy_le r.1.le m.1 (fun i hi => (o i hi).1) e
    have B := mul_nonneg (sum_nonneg fun i hi => (o i hi).1) ld
    simp only [rowMax, rowValue, Pi.add_apply]
    linarith)
  simp only [Pi.add_apply] at up
  rw [integral_add (((degree_mean d).1.fun_add (integrable_const 3)).fun_add (ir.mul_const _))
      (ia.mul_const _), integral_add ((degree_mean d).1.fun_add (integrable_const 3)) (ir.mul_const _),
    integral_add (degree_mean d).1 (integrable_const _), (degree_mean d).2, integral_const,
    probReal_univ, one_smul, integral_mul_const, integral_mul_const, integral_diag hd₀ hq he,
    ← S.value_eq he] at up
  linarith [F.potential_le hd₀ hq he]

/-- Random flows obey the slope inequality. -/
theorem RandomFlow.compare {P : Ω → ℝ} (F : RandomFlow d ρ W P f g) (hd : 1 < (d:ℝ))
    (hq : 0 < q) (he : 0 < η) :
    ((1 - ∫ ω, P ω ∂ρ) - regularized d q η)*log q +
      (-2)*(∫ w, η*full d q η (stationary d q η) w ∂roots d)*log η ≤ d+3+log d := by
  have i : Integrable P ρ := ((integrable_const (1:ℝ)).sub F.field.integrable_masses.1).congr
    (.of_forall fun ω => sub_sub_cancel 1 (P ω))
  have h := F.field.slope hd.le hq he
  rwa [integral_sub (integrable_const _) i, integral_const, probReal_univ, one_smul] at h

/-- **The slope inequality for flows**, uniform in q and η, with the monomer cost. -/
theorem compare {s : Star → ℝ} {f : Edge → ℝ} (hd : 1 < (d:ℝ)) (hq : 0 < q) (he : 0 < η)
    (F : IsFlow d s f) :
    ((∫ w, s w ∂roots d) - regularized d q η)*log q +
      (-2)*(∫ w, η*full d q η (stationary d q η) w ∂roots d)*log η ≤ d+3+log d :=
  (IsField.random (a := fun _ => 0) (b := fun _ => 0) ⟨F.ms, measurable_const, measurable_const,
    F.mf, F.bs.mono fun _ h => ⟨h.1, le_rfl, le_rfl⟩, F.bf, by simpa using F.out,
    by simpa using F.into⟩).slope hd.le hq he

end SparseLaw.Flow
