module

public import SparseLaw.Slope.PoissonLengthDerivative

@[expose] public section


/-! # The outer residual integral at every speed order -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Weak Slightly Chart
variable {d B q r y : ℝ} {n k : ℕ} (f : UnitTest n) (ps : List Slot)
    (h : 1 < d) (p : 0 < q) (b : 0 < B) (i : 0 < r) (j : r < 1)
    (a : Inward.interior d B q y) {μ : Measure Sums} [IsFiniteMeasure μ]
    (m : ∀ᵐ z ∂μ, 0 ≤ z.1 ∧ 0 ≤ z.2)

def positivePart (z : Sums) : Sums := (max 0 z.1,max 0 z.2)
lemma pos_meas : Measurable positivePart := by unfold positivePart; fun_prop
lemma pos_eq {z : Sums} (u : 0 ≤ z.1) (v : 0 ≤ z.2) : positivePart z = z :=
  Prod.ext (max_eq_right u) (max_eq_right v)

include h p b a in
lemma average_meas (t : k ≤ n+2) :
    Measurable (averageRead f ps d r k y ∘ positivePart) := by
  have w : Readable (fun s => applySlots d (logRead f.k.val k d r s y) ps) := Readable.slots (F := fun s => logRead f.k.val k d r s y) h (log_meas h b a p f t r) ps
  exact (w (show Measurable (Prod.snd : Sums × ℝ → ℝ) from measurable_snd) (pos_meas.comp measurable_fst)
    (fun _ => le_max_left _ _) (fun _ => le_max_left _ _)).stronglyMeasurable.integral_prod_right'.measurable

omit [IsFiniteMeasure μ] in
include h p b a m in
lemma average_aemeas (t : k ≤ n+2) :
    AEStronglyMeasurable (averageRead f ps d r k y) μ := by
  refine (average_meas (r := r) f ps h p b a t).aestronglyMeasurable.congr ?_
  filter_upwards [m] with z w
  rw [Function.comp_apply,pos_eq w.1 w.2]

include h p b i j a
lemma average_bound (l : 1 ≤ k+ranks (positions ps)) (t : k+ranks (positions ps) ≤ n+2)
    {z : Sums} (u : 0 ≤ z.1) (v : 0 ≤ z.2) :
    |averageRead f ps d r k y z| ≤ ∫ s, lengthBound n k d B q r s ps ∂expo :=
  norm_integral_le_of_norm_le (f := fun s => applySlots d (logRead f.k.val k d r s y) ps z)
    (bound_int ps h p b i j n k) (.of_forall fun s => fixed_bound h p b a ps l t f r s u v)

include m
lemma average_int (t : k+ranks (positions ps) ≤ n+2)
    (u : Integrable (fun z => log z.1) μ) (v : Integrable (fun z => log z.2) μ) :
    Integrable (averageRead f ps d r k y) μ := by
  by_cases l : 1 ≤ k+ranks (positions ps)
  · exact .of_bound (average_aemeas f ps h p b a m (by omega : k ≤ n+2)) _
      (m.mono fun _ w => average_bound f ps h p b i j a l t w.1 w.2)
  have e : k = 0 := by omega
  subst k
  cases ps with
  | cons w ps => rw [Family.order_cons] at l; omega
  | nil =>
    have c := log_base_int (z := Prod.fst) (s := Prod.snd)
      (p.trans (max_lt_iff.mp a).2) f measurable_fst
      (Measure.quasiMeasurePreserving_fst.ae m) (u.comp_fst expo) (v.comp_fst expo)
      ((length_int i j d y).comp_snd μ)
    exact c.integral_prod_left

theorem outer_deriv (t : k+ranks (positions ps) < n+2)
    (u : Integrable (fun z => log z.1) μ) (v : Integrable (fun z => log z.2) μ) :
    HasDerivAt (fun x => ∫ z, averageRead f ps d r k x z ∂μ)
      (∫ z, averageRead f ps d r (k+1) y z ∂μ) y := by
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := averageRead f ps d r k) (F' := averageRead f ps d r (k+1))
    (bound := fun _ => ∫ s, lengthBound n (k+1) d B q r s ps ∂expo)
    (s := {x | Inward.interior d B q x}) (interior_near a)
    ((interior_near a).mono fun x g => average_aemeas f ps h p b g m (by omega))
    (average_int f ps h p b i j a m t.le u v)
    (average_aemeas f ps h p b a m (by omega))
    (m.mono fun _ w x g => average_bound f ps h p b i j g (by omega) (by omega) w.1 w.2)
    (integrable_const _) (m.mono fun _ w x g => average_deriv f ps h p b i j g w.1 w.2 t)).2

end SparseLaw.Slope.LogInsert.Inward
