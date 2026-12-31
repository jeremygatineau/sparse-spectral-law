module

public import SparseLaw.Slope.PoissonExchange

@[expose] public section


/-! # Exact law derivative for the mixed log readings -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert
open Weak Inward Slightly

lemma Inward.choices_within {t : ℝ} {S : Set ℝ} (ps : List Ranked)
    (F : ℝ → List Slot → ℝ) (G : Bool → List Slot → ℝ) (c : ℝ)
    (h : ∀ w, w.map Prod.snd = ps →
      HasDerivWithinAt (fun x => F x w) (c*(G true w+G false w)) S t) :
    HasDerivWithinAt (fun x => choices ps (F x))
      (c*(choices ps (G true)+choices ps (G false))) S t := by
  induction ps generalizing F G with
  | nil => exact h [] rfl
  | cons p ps ih =>
    have j (i : Bool) := ih (fun x w => F x ((i,p)::w)) (fun b w => G b ((i,p)::w))
      (fun w e => h _ (by simp [e]))
    refine ((j true).add (j false)).congr_deriv ?_
    simp only [choices]
    ring

namespace Lists
variable (L : Lists) {B q x t : ℝ} {k n : ℕ} (f : UnitTest n)
    (b : 0 < B) (p : 0 < q) (a : Inward.interior L.d B q x)
    (U V : LogProb) (ht : t ∈ Icc (0:ℝ) 1)

lemma factor_succ (m : ℕ) : L.factor (m+1) = L.factor m*(L.d*L.s) := by
  rw [factor,factor,pow_succ,div_mul_eq_mul_div]

include b p a ht
lemma assigned_insertion (w : List Slot) (m : ℕ) (e : w.length = m)
    (l : k+ranks (positions w)+2 ≤ n+2) :
    HasDerivWithinAt (fun y => ∫ z, averageRead f w L.d L.r k x z ∂(L.along U V y).residual m)
      (L.d*L.s*((∫ z, averageRead f ((true,U.pair V,0)::w) L.d L.r k x z
        ∂(L.along U V t).residual (m+1))+
        ∫ z, averageRead f ((false,U.pair V,0)::w) L.d L.r k x z
          ∂(L.along U V t).residual (m+1))) (Icc 0 1) t := by
  obtain ⟨g,h⟩ := log_osc f w L.hd p b L.rp L.lt a l
  have j (P : LogProb) : Integrable (averageRead f w L.d L.r k x) (L.atLaw P).pair := by
    let T := L.atLaw P
    have r : Integrable log T.inputs := Survival.compound_log _ _ (T.live.mono fun _ v => v.le) P.logs
    exact average_int f w L.hd p b L.rp L.lt a T.pair_nn (by omega) (r.comp_fst _) (r.comp_snd _)
  have z : m = 0 → ∀ y, averageRead f w L.d L.r k x (0,y) = 0 := by
    intro v y
    have o : w = [] := List.length_eq_zero_iff.mp (e.trans v)
    simp [averageRead,o,applySlots,logRead]
  have i (side : Bool) :
      Integrable (averageRead f ((side,U.pair V,0)::w) L.d L.r k x) ((L.along U V t).residual (m+1)) := by
    obtain ⟨s,r⟩ := L.residual_logs (U.blend V t) (m+1)
    exact average_int f _ L.hd p b L.rp L.lt a ((L.along U V t).residual_nn _)
      (by rw [Family.order_cons]; dsimp; omega) s r
  rw [← integral_add (i true) (i false)]
  refine (L.residual_deriv U V h j ht m z).congr_deriv ?_
  apply congrArg (fun u : ℝ => L.d*L.s*u)
  apply integral_congr_ae
  filter_upwards [(L.along U V t).residual_nn (m+1)] with y v
  rw [exchange f w L.hd p b L.rp L.lt a v.1 v.2 _ _ _ (by omega),
    exchange f w L.hd p b L.rp L.lt a v.1 v.2 _ _ _ (by omega)]
  rfl

theorem J_insert (ps : List LogPair) (l : k+2*ps.length+2 ≤ n+2) :
    HasDerivWithinAt (fun y => L.J f.k.val k x (U.blend V y) ps)
      (L.J f.k.val k x (U.blend V t) (U.pair V::ps)) (Icc 0 1) t := by
  simp only [J,sumSides,List.length_cons,List.map_cons,choices,L.factor_succ,mul_assoc]
  apply HasDerivWithinAt.const_mul
  rw [← mul_assoc (L.d:ℝ)]
  let G := fun (i : Bool) (w : List Slot) =>
    ∫ z, averageRead f ((i,U.pair V,0)::w) L.d L.r k x z ∂(L.along U V t).residual (ps.length+1)
  exact choices_within (ps.map (fun p => (p,0))) (fun y w => ∫ z, averageRead f w L.d L.r k x z
    ∂(L.along U V y).residual ps.length) G (L.d*L.s)
      (fun w e => L.assigned_insertion f b p a U V ht w ps.length
        (by simpa using congrArg List.length e) (by rwa [zero_ranks ps w e]))

end Lists
end SparseLaw.Slope.LogInsert
