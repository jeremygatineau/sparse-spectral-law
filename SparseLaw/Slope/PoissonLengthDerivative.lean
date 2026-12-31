module

public import SparseLaw.Slope.PoissonPairSplit

@[expose] public section


/-! # Speed differentiation through the geometric length average -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Weak Slightly Chart
variable {d B q r y : ℝ} {n k : ℕ} {z : Sums} (f : UnitTest n) (ps : List Slot)
    (h : 1 < d) (p : 0 < q) (b : 0 < B) (i : 0 < r) (j : r < 1)
    (a : Inward.interior d B q y) (u : 0 ≤ z.1) (v : 0 ≤ z.2)

def averageRead (d r : ℝ) (k : ℕ) (y : ℝ) (z : Sums) :=
  ∫ s, applySlots d (logRead f.k.val k d r s y) ps z ∂expo

include h p b i j in
lemma bound_int (n k : ℕ) :
    Integrable (fun s => lengthBound n k d B q r s ps) expo := by
  let D := (d-1)/(1-r)/B/q
  have m := ((major_int (n+1) (budget (n+1) D)).const_mul (B^k)).mul_const (norms (positions ps))
  have g : Measurable (fun s => (Length.index r s : ℝ)) :=
    (measurable_of_countable (fun i : ℕ => (i:ℝ))).comp (Length.mi r)
  have c : Measurable (fun s => logCost (n+1) d B q r s) := by
    unfold logCost lengthCost
    fun_prop
  have e (k : ℕ) : Measurable (fun s => chainCost (logCost (n+1) d B q r s) k) := by
    induction k with
    | zero => exact measurable_const
    | succ k ih => simp only [chainCost]; fun_prop
  refine m.mono' (by unfold lengthBound; dsimp only; fun_prop) ?_
  filter_upwards [expo_pos] with s t
  have w : 0 ≤ logCost (n+1) d B q r s := by
    unfold logCost lengthCost
    have := ratio_nn zero_le_one (n+1)
    have := ratio_nn (by positivity : 0 ≤ (2:ℝ)^(n+1+1)) (n+1)
    positivity
  have := chain_nn (M := logCost (n+1) d B q r s) (n+1)
  have m' := norms_nn (positions ps)
  unfold lengthBound
  dsimp only
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (major_bound h b p i j t (le_refl D) _) (by positivity)) m'

include h p b a u v
lemma at_length_meas (t : k ≤ n+2) :
    Measurable (fun s => applySlots d (logRead f.k.val k d r s y) ps z) :=
  Readable.slots (F := fun s => logRead f.k.val k d r s y) h (log_meas h b a p f t r)
    ps measurable_id measurable_const (fun _ => u) (fun _ => v)

include i j
lemma at_length_int (t : k+ranks (positions ps) ≤ n+2) :
    Integrable (fun s => applySlots d (logRead f.k.val k d r s y) ps z) expo := by
  by_cases l : 1 ≤ k+ranks (positions ps)
  · exact (bound_int ps h p b i j n k).mono'
      (at_length_meas f ps h p b a u v (by omega : k ≤ n+2)).aestronglyMeasurable
      (.of_forall fun s => fixed_bound h p b a ps l t f r s u v)
  have e : k = 0 := by omega
  subst k
  cases ps with
  | cons w ps => rw [Family.order_cons] at l; omega
  | nil =>
    exact log_base_int (z := fun _ => z) (s := id) (p.trans (max_lt_iff.mp a).2) f
      measurable_const (.of_forall fun _ => ⟨u,v⟩) (integrable_const _) (integrable_const _)
      (length_int i j d y)

theorem average_deriv (t : k+ranks (positions ps) < n+2) :
    HasDerivAt (fun x => averageRead f ps d r k x z) (averageRead f ps d r (k+1) y z) y := by
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x s => applySlots d (logRead f.k.val k d r s x) ps z)
    (F' := fun x s => applySlots d (logRead f.k.val (k+1) d r s x) ps z)
    (bound := fun s => lengthBound n (k+1) d B q r s ps)
    (s := {x | Inward.interior d B q x}) (interior_near a)
    ((interior_near a).mono fun x g =>
      (at_length_meas f ps h p b g u v (by omega : k ≤ n+2)).aestronglyMeasurable)
    (at_length_int f ps h p b i j a u v t.le)
    (at_length_meas f ps h p b a u v (by omega : k+1 ≤ n+2)).aestronglyMeasurable
    (.of_forall fun s x g => fixed_bound h p b g ps (by omega) (by omega) f r s u v)
    (bound_int ps h p b i j n (k+1))
    (.of_forall fun s x g => (logFamily f r s h p b).derivative g u v ps t)).2

end SparseLaw.Slope.LogInsert.Inward
