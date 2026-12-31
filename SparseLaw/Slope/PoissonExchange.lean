module

public import SparseLaw.Slope.PoissonDirac

@[expose] public section


/-! # Exchange one more distinguished mark with the independent length -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Weak Slightly
variable {d B q r y : ℝ} {n k : ℕ} {z : Sums} (f : UnitTest n) (ps : List Slot)
  (h : 1 < d) (p : 0 < q) (b : 0 < B) (i : 0 < r) (j : r < 1)
  (a : Inward.interior d B q y) (u : 0 ≤ z.1) (v : 0 ≤ z.2)
include h p b i j a u v

lemma joint_int (side : Bool) (P : LogProb) (t : k+ranks (positions ps) ≤ n+2) :
    Integrable (fun w : ℝ × ℝ =>
      applySlots d (logRead f.k.val k d r w.1 y) ps (addMark d side z w.2))
      (expo.prod P.law) := by
  have l := addMark_nn (zero_lt_one.trans h) u v side
  have m := addMark_meas d side z
  by_cases w : 1 ≤ k+ranks (positions ps)
  · refine ((bound_int ps h p b i j n k).comp_fst P.law).mono' ?_
      (.of_forall fun x => fixed_bound h p b a ps w t f r x.1 (l _).1 (l _).2)
    exact (Readable.slots (F := fun s => logRead f.k.val k d r s y) h
      (log_meas h b a p f (by omega : k ≤ n+2) r) ps measurable_fst
      (m.comp measurable_snd) (fun _ => (l _).1) (fun _ => (l _).2)).aestronglyMeasurable
  have e : k = 0 := by omega
  subst k
  cases ps with
  | cons w₀ ps => rw [Family.order_cons] at w; omega
  | nil =>
    obtain ⟨c,g⟩ := mark_int (zero_lt_one.trans h) u v P.moment side
    exact log_base_int (z := addMark d side z ∘ Prod.snd) (s := Prod.fst)
      (p.trans (max_lt_iff.mp a).2) f (m.comp measurable_snd) (.of_forall fun w => l w.2)
      (c.comp_snd expo) (g.comp_snd expo) ((length_int i j d y).comp_fst P.law)

theorem exchange (side : Bool) (U V : LogProb) (t : k+ranks (positions ps) ≤ n+2) :
    averageRead f ((side,U.pair V,0)::ps) d r k y z =
      (U.pair V).applyDiff (fun x => averageRead f ps d r k y (addMark d side z x)) := by
  let F (s x : ℝ) := applySlots d (logRead f.k.val k d r s y) ps (addMark d side z x)
  have c (P : LogProb) : Integrable (Function.uncurry F) (expo.prod P.law) :=
    joint_int f ps h p b i j a u v side P t
  change (∫ s, (∫ x, F s x ∂V.law)-(∫ x, F s x ∂U.law) ∂expo) =
    (∫ x, ∫ s, F s x ∂expo ∂V.law)-(∫ x, ∫ s, F s x ∂expo ∂U.law)
  erw [integral_sub (c V).integral_prod_left (c U).integral_prod_left,
    integral_integral_swap (c V),integral_integral_swap (c U)]

end SparseLaw.Slope.LogInsert.Inward
