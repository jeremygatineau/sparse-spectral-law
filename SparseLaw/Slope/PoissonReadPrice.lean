module

public import SparseLaw.Slope.PoissonOuter

@[expose] public section


/-! # Speed derivatives of the actual signed readings -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert
open Weak Inward Slightly Survival

namespace Inward
lemma choices_deriv {x : ℝ} (ps : List Ranked) (F : ℝ → List Slot → ℝ) (G : List Slot → ℝ)
    (h : ∀ w, w.map Prod.snd = ps → HasDerivAt (fun y => F y w) (G w) x) :
    HasDerivAt (fun y => choices ps (F y)) (choices ps G) x := by
  induction ps generalizing F G with
  | nil => exact h [] rfl
  | cons p ps ih =>
    exact (ih (fun y w => F y ((true,p)::w)) (fun w => G ((true,p)::w))
      (fun w e => h _ (by simp [e]))).add
      (ih (fun y w => F y ((false,p)::w)) (fun w => G ((false,p)::w))
        (fun w e => h _ (by simp [e])))

lemma zero_ranks (ps : List LogPair) (w : List Slot)
    (e : w.map Prod.snd = ps.map (fun p => (p,0))) :
    ranks (positions w) = 2*ps.length := by
  rw [rank_eq,e]
  clear e
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [order,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

variable {d B q y : ℝ} {μ : Measure Sums} [IsFiniteMeasure μ]

lemma radial_outer (h : 1 < d) (b : 0 < B) (a : Inward.interior d B q y)
    (m : ∀ᵐ z ∂μ, 0 ≤ z.1 ∧ 0 ≤ z.2) (ps : List Slot) (k : ℕ) :
    HasDerivAt (fun x => ∫ z, applySlots d (radialRead k d x) ps z ∂μ)
      (∫ z, applySlots d (radialRead (k+1) d y) ps z ∂μ) y := by
  have c (l : ℕ) (x : ℝ) (g : Inward.interior d B q x) :
      AEStronglyMeasurable (applySlots d (radialRead l d x) ps) μ := by
    have j : Measurable (applySlots d (radialRead l d x) ps ∘ positivePart) :=
      Readable.slots (F := fun _ => radialRead l d x) h (radial_meas h b g l) ps
        (measurable_const (a := 0)) pos_meas (fun _ => le_max_left _ _) (fun _ => le_max_left _ _)
    refine j.aestronglyMeasurable.congr ?_
    filter_upwards [m] with z v
    rw [Function.comp_apply,pos_eq v.1 v.2]
  let T := radialFamily (q := q) (k+ranks (positions ps)+1) h b
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x => applySlots d (radialRead k d x) ps)
    (F' := fun x => applySlots d (radialRead (k+1) d x) ps)
    (bound := fun _ => T.M (k+1) ps)
    (s := {x | Inward.interior d B q x}) (interior_near a)
    ((interior_near a).mono (c k))
    (.of_bound (c k y a) _ (m.mono fun _ w => assigned_radial ps h w.1 w.2 b a k))
    (c (k+1) y a)
    (m.mono fun _ w x g => assigned_radial ps h w.1 w.2 b g (k+1))
    (integrable_const _) (m.mono fun _ w x g => T.derivative g w.1 w.2 ps (by omega))).2

end Inward

namespace Lists
variable (L : Lists) {B q x : ℝ} {k n : ℕ}

lemma residual_le (n : ℕ) : L.residual n ≤ L.pair := by
  match n with
  | 0 => exact L.kept_le
  | 1 => exact Measure.restrict_le_self
  | _+2 => exact le_rfl

theorem J_price (f : UnitTest n) (b : 0 < B) (p : 0 < q) (a : Inward.interior L.d B q x)
    (P : LogProb) (ps : List LogPair) (t : k+2*ps.length < n+2) :
    HasDerivAt (fun y => L.J f.k.val k y P ps) (L.J f.k.val (k+1) x P ps) x := by
  unfold J sumSides
  apply HasDerivAt.const_mul
  apply choices_deriv
  intro w e
  let T := L.atLaw P
  have j : Integrable log T.inputs := compound_log _ _ (T.live.mono fun _ v => v.le) P.logs
  exact outer_deriv f w L.hd p b L.rp L.lt a (T.residual_nn ps.length)
    (by rwa [zero_ranks ps w e]) ((j.comp_fst T.inputs).mono_measure (T.residual_le _))
    ((j.comp_snd T.inputs).mono_measure (T.residual_le _))

theorem radialJ_price (b : 0 < B) (a : Inward.interior L.d B q x)
    (P : LogProb) (ps : List LogPair) (k : ℕ) :
    HasDerivAt (fun y => L.radialJ k y P ps) (L.radialJ (k+1) x P ps) x := by
  unfold radialJ sumSides
  apply HasDerivAt.const_mul
  apply choices_deriv
  intro w _
  split
  · exact radial_outer L.hd b a (L.atLaw P).pair_nn w k
  exact radial_outer L.hd b a ((L.atLaw P).residual_nn _) w k

end Lists
end SparseLaw.Slope.LogInsert
