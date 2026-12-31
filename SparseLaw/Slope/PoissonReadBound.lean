module

public import SparseLaw.Slope.PoissonRead

@[expose] public section


/-! # The mixed log estimate at arbitrary probability inputs -/
open MeasureTheory Set Real Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open Weak Slightly Inward
variable (L : Lists) {B q x D : ℝ} {k n : ℕ}

lemma charge_atLaw (P : LogProb) (b : ℕ) : (L.atLaw P).charge b = L.charge b := by
  match b with
  | 0 => rw [charge_zero,charge_zero]
  | 1 => rw [charge_one,charge_one]; rfl
  | b+2 => rw [charge_more,charge_more]; rfl

def testCost (n : ℕ) (D : ℝ) := ∫ s, major (n+1) (budget (n+1) D) s ∂expo

theorem J_bound (b : 0 < B) (p : 0 < q) (a : interior L.d B q x)
    (g : ((L.d:ℝ)-1)/(1-L.r)/B/q ≤ D)
    (P : LogProb) (ps : List Ranked) (l : 1 ≤ k+order ps)
    (t : k+order ps ≤ n+2) (f : UnitTest n) :
    |L.J f.k.val k x P (ps.map Prod.fst)| ≤
      (L.charge ps.length*2^ps.length*B^k*testCost n D)*size ps := by
  rw [J,List.length_map,choices_eq,abs_mul,abs_of_pos (L.factor_pos _)]
  let μ := (L.atLaw P).residual ps.length
  let M := B^k*testCost n D*size ps
  have z (u : Sums) (v : 0 ≤ u.1 ∧ 0 ≤ u.2) (w : List Slot) (h : w.map Prod.snd = ps) :
      |∫ s, applySlots L.d (logRead f.k.val k L.d L.r s x) w u ∂expo| ≤ M := by
    have e : ranks (positions w) = order ps := by rw [rank_eq,h]
    have j := assigned_log w L.hd v.1 v.2 b a p L.rp L.lt g (k := k)
      (by rwa [e]) (by rwa [e]) f
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (f := fun s => applySlots L.d (logRead f.k.val k L.d L.r s x) w u) (((major_int (n+1) (budget (n+1) D)).const_mul
      (B^k)).mul_const (norms (positions w))) j).trans_eq ?_
    rw [integral_mul_const,integral_const_mul,size_eq,h]
    rfl
  refine (mul_le_mul_of_nonneg_left (choices_bound (M := M*μ.real univ) ps _ ?_)
    (L.factor_pos _).le).trans_eq ?_
  · intro w h
    simp only [reset_eq]
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (f := fun u => ∫ s, applySlots L.d (logRead f.k.val k L.d L.r s x) w u ∂expo) (C := M)
      (((L.atLaw P).residual_nn ps.length).mono fun u v => z u v w h))
  rw [← L.charge_atLaw P]
  change L.factor ps.length*(2^ps.length*(M*μ.real univ)) =
    L.factor ps.length*μ.real univ*2^ps.length*B^k*testCost n D*size ps
  unfold M
  ring

end SparseLaw.Slope.LogInsert.Lists
