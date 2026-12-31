module

public import SparseLaw.Slope.PoissonLogInsertion

@[expose] public section


/-! # Exact law derivative of the radial reading on arbitrary probability segments -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open Weak Inward Slightly

variable (L : Lists) {B q x t : ℝ} (b : 0 < B) (a : Inward.interior L.d B q x)
    (U V : LogProb) (ht : t ∈ Icc (0:ℝ) 1)
include b a

lemma radial_osc (w : List Slot) (k : ℕ) :
    ∃ g, Oscillation L.d (applySlots L.d (radialRead k L.d x) w) g := by
  let M := B^k*Chart.ratioCost (2^(k+ranks (positions w))) (k+ranks (positions w))*norms (positions w)
  refine ⟨fun _ => M+M,L.dp,?_,fun _ => integrable_const _,fun z u v i s => ?_⟩
  · exact Readable.slots (F := fun _ => radialRead k L.d x) L.hd (radial_meas L.hd b a k) w
      (measurable_const (a := 0)) pos_meas (fun _ => le_max_left _ _) (fun _ => le_max_left _ _)
  have m := addMark_nn L.dp u v i
  exact (abs_sub _ _).trans (add_le_add (assigned_radial w L.hd (m s).1 (m s).2 b a k)
    (assigned_radial w L.hd (m 0).1 (m 0).2 b a k))

include ht
lemma radial_assigned (w : List Slot) (k m : ℕ) (l : w.length = m) :
    HasDerivWithinAt (fun y => ∫ z, applySlots L.d (radialRead k L.d x) w z
        ∂(if m = 0 then (L.along U V y).pair else (L.along U V y).residual m))
      (L.d*L.s*((∫ z, applySlots L.d (radialRead k L.d x) ((true,U.pair V,0)::w) z
        ∂(L.along U V t).residual (m+1))+
        ∫ z, applySlots L.d (radialRead k L.d x) ((false,U.pair V,0)::w) z
          ∂(L.along U V t).residual (m+1))) (Icc 0 1) t := by
  obtain ⟨g,h⟩ := L.radial_osc b a w k
  have j (P : LogProb) := L.radial_int b a (L.atLaw P).pair_nn w k
  have i (side : Bool) := L.radial_int b a ((L.along U V t).residual_nn (m+1))
    ((side,U.pair V,0)::w) k
  rw [← integral_add (i true) (i false)]
  by_cases z : m = 0
  · subst z
    simp only [↓reduceIte]
    refine (L.full_deriv U V h j ht).congr_deriv ?_
    have e := (L.along U V t).split_mean (L.step_int U V h (U.blend V t))
    have z : w = [] := List.length_eq_zero_iff.mp l
    subst w
    have c : Inward.step L.d (applySlots L.d (radialRead k L.d x) []) (U.pair V) (0,0) = 0 := by
      simp [Inward.step,LogPair.applyDiff,applySlots,addMark,radialRead]
    rw [c,mul_zero,zero_add] at e
    exact congrArg (fun y : ℝ => L.d*L.s*y) e
  simp only [z,↓reduceIte]
  exact L.residual_deriv U V h j ht m (fun r => (z r).elim)

theorem radialJ_insert (ps : List LogPair) (k : ℕ) :
    HasDerivWithinAt (fun y => L.radialJ k x (U.blend V y) ps)
      (L.radialJ k x (U.blend V t) (U.pair V::ps)) (Icc 0 1) t := by
  simp only [radialJ,sumSides,List.length_cons,List.map_cons,choices,Nat.succ_ne_zero,↓reduceIte]
  rw [pow_succ ((L.d:ℝ)*L.s) ps.length,← div_mul_eq_mul_div,mul_assoc]
  apply HasDerivWithinAt.const_mul
  let G := fun (i : Bool) (w : List Slot) =>
    ∫ z, applySlots L.d (radialRead k L.d x) ((i,U.pair V,0)::w) z ∂(L.along U V t).residual (ps.length+1)
  exact choices_within (ps.map (fun p => (p,0))) (fun y w =>
    ∫ z, applySlots L.d (radialRead k L.d x) w z
    ∂(if ps.length = 0 then (L.along U V y).pair else (L.along U V y).residual ps.length)) G (L.d*L.s)
      (fun w e => L.radial_assigned b a U V ht w k ps.length
        (by simpa using congrArg List.length e))

end SparseLaw.Slope.LogInsert.Lists
