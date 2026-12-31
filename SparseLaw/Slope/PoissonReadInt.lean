module

public import SparseLaw.Slope.PoissonReadMeas
public import SparseLaw.Slope.PoissonMoment

@[expose] public section


/-! # Integrability of the primitive prior to the first signed insertion -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Weak Length Survival Slightly
variable {d B q y r : ℝ} {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ] {z : Ω → Sums} {s : Ω → ℝ}

lemma log_base_int (p : 0 < price (d-1) y) (f : UnitTest n)
    (m : Measurable z) (a : ∀ᵐ w ∂μ, 0 ≤ (z w).1 ∧ 0 ≤ (z w).2)
    (u : Integrable (fun w => log (z w).1) μ) (v : Integrable (fun w => log (z w).2) μ)
    (t : Integrable (fun w => shift d r (s w) y) μ) :
    Integrable (fun w => logRead f.k.val 0 d r (s w) y (z w)) μ := by
  have l : Integrable (fun w => log (price (d-1) y+(z w).1*(z w).2)) μ := by
    refine (((integrable_const |log (price (d-1) y)|).add (u.abs.add v.abs)).add
      (integrable_const |log 2|)).mono' ((m.fst.mul m.snd).const_add _).log.aestronglyMeasurable ?_
    filter_upwards [a] with w h
    exact (abs_log_add p.le (mul_nonneg h.1 h.2)).trans
      (add_le_add (add_le_add le_rfl (abs_log_mul _ _)) le_rfl)
  have j : Integrable (fun w => anti f.k.val (output d r (s w) (z w).1 (z w).2 y)) μ :=
    ((t.add u).sub l).abs.mono' ((anti_cont _).comp_aestronglyMeasurable
      ((t.add u).sub l).aestronglyMeasurable) (.of_forall fun _ => f.zero _)
  refine (j.indicator (measurableSet_eq_fun m.fst (measurable_const (a := 0))).compl).congr (.of_forall fun w => ?_)
  by_cases e : (z w).1 = 0 <;> simp [e,indicator,logRead]

lemma addMark_nn (h : 0 < d) {z : Sums} (u : 0 ≤ z.1) (v : 0 ≤ z.2) (b : Bool) (t : ℝ) :
    0 ≤ (addMark d b z t).1 ∧ 0 ≤ (addMark d b z t).2 := by
  cases b <;> simp only [addMark,↓reduceIte,Bool.false_eq_true] <;> constructor <;> positivity

lemma addMark_meas (d : ℝ) (b : Bool) (z : Sums) : Measurable (addMark d b z) := by
  unfold addMark; cases b <;> simp <;> fun_prop

lemma mark_int (h : 0 < d) {z : Sums} (u : 0 ≤ z.1) (v : 0 ≤ z.2)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (l : Integrable (fun x => x) μ) (b : Bool) :
    Integrable (fun x => log (addMark d b z x).1) μ ∧
    Integrable (fun x => log (addMark d b z x).2) μ := by
  have e (R : ℝ) (a : 0 ≤ R) : Integrable (fun x => log (R+exp x/d)) μ := by
    refine (((integrable_const |log R|).add (l.abs.add (integrable_const |log d|))).add
      (integrable_const |log 2|)).mono' ((measurable_exp.div_const d).const_add R).log.aestronglyMeasurable ?_
    refine .of_forall fun x => ?_
    have j := abs_log_div (exp x) d
    rw [log_exp] at j
    exact (abs_log_add a (div_pos (exp_pos _) h).le).trans
      (add_le_add (add_le_add le_rfl j) le_rfl)
  cases b
  · exact ⟨integrable_const (log z.1),e _ v⟩
  exact ⟨e _ u,integrable_const (log z.2)⟩

lemma length_int (r0 : 0 < r) (r1 : r < 1) (d y : ℝ) :
    Integrable (fun s => shift d r s y) expo := by
  let t := d*price (d-1) y
  have p := neg_pos.mpr (Real.log_neg r0 r1)
  refine ((Cubic.mean_length.1.div_const (-log r)).mul_const |log t|).mono'
    ((mf _ _).log.aestronglyMeasurable) ?_
  filter_upwards [expo_pos] with s i
  simp only [shift,Length.factor,Real.norm_eq_abs,Real.log_pow,Real.log_inv,abs_mul,abs_neg,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (div_pos i p).le) (abs_nonneg _)

end SparseLaw.Slope.LogInsert.Inward
