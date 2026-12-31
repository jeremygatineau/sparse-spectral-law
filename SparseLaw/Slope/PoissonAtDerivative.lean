module

public import SparseLaw.Slope.PoissonAtLength

@[expose] public section


/-! # Differentiation under the successive signed integrations -/
open MeasureTheory Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Weak Chart

structure Family (d B q : ℝ) (N : ℕ) where
  F : ℕ → ℝ → Sums → ℝ
  M : ℕ → List Slot → ℝ
  hd : 1 < d
  meas : ∀ k ≤ N, ∀ y, Inward.interior d B q y → Readable (fun _ => F k y)
  next : ∀ k < N, ∀ y, Inward.interior d B q y → ∀ z : Sums, 0 ≤ z.1 → 0 ≤ z.2 →
    HasDerivAt (fun x => F k x z) (F (k+1) y z) y
  bound : ∀ k ps, 1 ≤ k+ranks (positions ps) → k+ranks (positions ps) ≤ N →
    ∀ y, Inward.interior d B q y → ∀ z : Sums, 0 ≤ z.1 → 0 ≤ z.2 →
    |applySlots d (F k y) ps z| ≤ M k ps
  base : ∀ y, Inward.interior d B q y → ∀ z : Sums, 0 ≤ z.1 → 0 ≤ z.2 →
    ∀ b (μ : Measure ℝ) [IsProbabilityMeasure μ], Integrable (fun x => x) μ →
      Integrable (fun t => F 0 y (addMark d b z t)) μ

namespace Family
variable {d B q y : ℝ} {N n k : ℕ} {z : Sums} (T : Family d B q N)
    (a : Inward.interior d B q y) (u : 0 ≤ z.1) (v : 0 ≤ z.2)

lemma order_cons (p : Slot) (ps : List Slot) :
    ranks (positions (p::ps)) = p.2.2+2+ranks (positions ps) := by
  rw [rank_eq,rank_eq]; simp [order]

include a u v
lemma mark_meas (ps : List Slot) (i : Bool) (t : k ≤ N) :
    Measurable (fun x => applySlots d (T.F k y) ps (addMark d i z x)) := by
  have j := addMark_nn (zero_lt_one.trans T.hd) u v i
  exact Readable.slots (F := fun _ => T.F k y) T.hd (T.meas k t y a) ps (measurable_const (a := 0))
    (addMark_meas _ _ _) (fun x => (j x).1) (fun x => (j x).2)

lemma mark_integrable (ps : List Slot) (i : Bool) (t : k+ranks (positions ps) ≤ N)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Integrable (fun x => x) μ) :
    Integrable (fun x => applySlots d (T.F k y) ps (addMark d i z x)) μ := by
  by_cases b : 1 ≤ k+ranks (positions ps)
  · have j := addMark_nn (zero_lt_one.trans T.hd) u v i
    exact .of_bound (T.mark_meas a u v ps i (by omega : k ≤ N)).aestronglyMeasurable _
      (.of_forall fun x => T.bound k ps b t y a _ (j x).1 (j x).2)
  have e : k = 0 := by omega
  subst k
  cases ps with
  | nil => exact T.base y a z u v i μ h
  | cons p ps => rw [order_cons] at b; omega

theorem derivative (ps : List Slot) (t : k+ranks (positions ps) < N) :
    HasDerivAt (fun x => applySlots d (T.F k x) ps z)
      (applySlots d (T.F (k+1) y) ps z) y := by
  induction ps generalizing z y with
  | nil => exact T.next k (by omega) y a z u v
  | cons p ps ih =>
    rw [order_cons] at t
    have j := addMark_nn (zero_lt_one.trans T.hd) u v p.1
    have m (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : Integrable (fun x => x) μ) :
        HasDerivAt (fun x => ∫ l, applySlots d (T.F k x) ps (addMark d p.1 z l) ∂μ)
          (∫ l, applySlots d (T.F (k+1) y) ps (addMark d p.1 z l) ∂μ) y := by
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun x l => applySlots d (T.F k x) ps (addMark d p.1 z l))
        (F' := fun x l => applySlots d (T.F (k+1) x) ps (addMark d p.1 z l))
        (bound := fun _ => T.M (k+1) ps) (s := {x | Inward.interior d B q x}) (interior_near a)
        ((interior_near a).mono fun x w => (T.mark_meas w u v ps p.1 (by omega : k ≤ N)).aestronglyMeasurable)
        (T.mark_integrable a u v ps p.1 (by omega) h)
        (T.mark_meas a u v ps p.1 (by omega : k+1 ≤ N)).aestronglyMeasurable
        (.of_forall fun l x w => T.bound _ _ (by omega) (by omega) x w _ (j l).1 (j l).2)
        (integrable_const _) (.of_forall fun l x w => ih w (j l).1 (j l).2 (by omega))).2
    exact (m _ p.2.1.second).sub (m _ p.2.1.first)

end Family
end SparseLaw.Slope.LogInsert.Inward
