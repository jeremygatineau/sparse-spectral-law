module

public import SparseLaw.Slope.TaylorLawCharges

@[expose] public section


/-! # A common finite budget for the scalar reads of every admissible rank -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert
open Slightly Inward Weak

namespace Nodes
variable (s : Slots)
lemma order_swap : Inward.order (s.map Prod.swap) = used s := by
  simp [Inward.order,used,Function.comp_def]

lemma size_swap : Inward.size (s.map Prod.swap) = size s := by
  simp [Inward.size,size,Function.comp_def]

lemma slots_length : s.length ≤ used s := by
  have q := used_lower s
  rw [List.length_map] at q
  omega

end Nodes

namespace Lists
variable {D B q : ℝ} {n k : ℕ} (L : Lists)

def ceiling (N : ℕ) (D B : ℝ) :=
  8 * (1+|D|)^N * 2^N * (1+|B|)^N

lemma ceiling_nn (N : ℕ) (D B : ℝ) : 0 ≤ ceiling N D B := by unfold ceiling; positivity

def scalarCap (N : ℕ) :=
  ∑ i ∈ Finset.range (N+1), Chart.ratioCost (2^i) i

def lawCap (n : ℕ) (D B q : ℝ) :=
  ceiling (n+2) D B * |testCost n (D/B/q)|

def radialCap (N : ℕ) (D B : ℝ) := ceiling N D B * scalarCap N

lemma lawCap_nn (n : ℕ) (D B q : ℝ) : 0 ≤ lawCap n D B q :=
  mul_nonneg (ceiling_nn _ _ _) (abs_nonneg _)

lemma scalarCap_le (h : k ≤ n) : Chart.ratioCost (2^k) k ≤ scalarCap n :=
  Finset.single_le_sum (f := fun i => Chart.ratioCost (2^i) i)
    (fun i _ => ratio_nn (by positivity) _) (Finset.mem_range.mpr (by omega))

lemma radialCap_nn (n : ℕ) (D B : ℝ) : 0 ≤ radialCap n D B :=
  mul_nonneg (ceiling_nn _ _ _) ((ratio_nn (by positivity) _).trans (scalarCap_le (Nat.zero_le _)))

lemma ceiling_bound {z : ℝ} {m : ℕ} (hd : 0 ≤ D) (hb : 0 ≤ B)
    (h : z ≤ 8 * D^m) (a : m ≤ n) (l : k ≤ n) :
    z*2^m*B^k ≤ ceiling n D B := by
  have i : D^m ≤ (1+|D|)^n := by
    refine (pow_le_pow_left₀ hd (show D ≤ 1+|D| by linarith [le_abs_self D]) m).trans ?_
    exact pow_le_pow_right₀ (by simp) a
  have j : B^k ≤ (1+|B|)^n := by
    refine (pow_le_pow_left₀ hb (show B ≤ 1+|B| by linarith [le_abs_self B]) k).trans ?_
    exact pow_le_pow_right₀ (by simp) l
  unfold ceiling
  gcongr
  · exact h.trans (mul_le_mul_of_nonneg_left i (by norm_num))
  · norm_num

lemma J_budget (hd : (L.d:ℝ) ≤ D) (b : 0 < B) (p : 0 < q)
    {x : ℝ} (a : interior L.d B q x) (P : LogProb) (s : Nodes.Slots)
    (l : 1 ≤ k+Nodes.used s) (t : k+Nodes.used s ≤ n+2) (f : UnitTest n) :
    |L.J f.k.val k x P (s.map Prod.snd)| ≤ lawCap n D B q * Nodes.size s := by
  have g := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (L.speed_envelope.trans hd) b.le) p.le
  have e := L.J_bound b p a g P (s.map Prod.swap) (k := k)
    (by rwa [Nodes.order_swap]) (by rwa [Nodes.order_swap]) f
  simp only [List.map_map,Function.comp_def,Prod.fst_swap,Nodes.size_swap,List.length_map] at e
  have d := L.dp.trans_le hd
  have z : L.charge s.length ≤ 8 * D^s.length :=
    (L.charge_bound hd _).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  refine e.trans (mul_le_mul_of_nonneg_right ?_ (Nodes.size_nn s))
  have y : 0 ≤ L.charge s.length := mul_nonneg (L.factor_pos _).le measureReal_nonneg
  unfold lawCap
  refine mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity) |>.trans ?_
  exact mul_le_mul_of_nonneg_right (ceiling_bound d.le b.le z (by have := Nodes.slots_length s; omega)
    (by omega)) (abs_nonneg _)

lemma radial_budget (hd : (L.d:ℝ) ≤ D) (b : 0 < B)
    {x : ℝ} (a : interior L.d B q x) (P : LogProb) (s : Nodes.Slots)
    (t : k+Nodes.used s ≤ n) :
    |L.radialJ k x P (s.map Prod.snd)| ≤ radialCap n D B * Nodes.size s := by
  have e := L.radialJ_bound b a P (s.map Prod.swap) k
  simp only [Nodes.order_swap,Nodes.size_swap,List.map_map,Function.comp_def,
    Prod.fst_swap,List.length_map] at e
  have d := L.dp.trans_le hd
  exact e.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (ceiling_bound d.le b.le (L.radialCharge_bound hd _)
      (by have := Nodes.slots_length s; omega) (by omega))
      (scalarCap_le t) (ratio_nn (by positivity) _) (ceiling_nn _ _ _)) (Nodes.size_nn s))

end Lists
end SparseLaw.Slope.LogInsert
