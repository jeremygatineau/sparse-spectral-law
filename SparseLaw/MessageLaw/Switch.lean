module

public import SparseLaw.MessageLaw.Weight

@[expose] public section


/-! # The contribution of the opposite list to the curvature

The factor `t * b ≤ B` absorbs the part proportional to the inserted
mark. The remaining term is at most `δ` times a third moment, uniformly
even at zero. This estimate uses the same regularizer on the two lists. -/

noncomputable section
namespace SparseLaw.MessageLaw
open FiniteLaw

variable {d q s u t δ x : ℝ}

lemma switch_le (hd : 0 < d) (hq : 0 < q) (hs : 0 ≤ s) (hu : 0 ≤ u) (ht : 0 ≤ t) :
    t*b d q s u t ≤ B d q s u t := by
  have nn := B_nonneg hd hq hs hu ht
  have tB : t * B d q s u t ≤ d := by
    unfold B out
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    field_simp
    nlinarith only [mul_pos hd hq, mul_nonneg hd.le (mul_nonneg hs hu)]
  unfold b
  rw [← mul_div_assoc, div_le_iff₀ hd, sq, ← mul_assoc, mul_comm _ d]
  exact mul_le_mul_of_nonneg_right tB nn

lemma switch_excess (hd : 0 < d) (hq : 0 < q) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (ht : 0 ≤ t) (hδ : 0 < δ) (hx : 0 ≤ x) :
    (t+δ)*(b d q s u t ^ 2*(x/(B d q s u t+δ))) - b d q s u t*x ≤
      δ*x*(B d q s u t)^3/d^2 := by
  have hb := b_nonneg hd q s u t
  have hn := B_nonneg hd hq hs hu ht
  have h := mul_le_mul_of_nonneg_right (switch_le hd hq hs hu ht) (mul_nonneg hb hx)
  rw [sub_le_iff_le_add, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  unfold b at *
  field_simp
  field_simp at h
  nlinarith only [h, mul_nonneg (mul_nonneg (mul_nonneg hδ.le hx) hd.le)
      (sq_nonneg (B d q s u t)), mul_nonneg (mul_nonneg (sq_nonneg δ) hx)
      (pow_nonneg hn 3)]

namespace Bounds

def switchCost (D : Bounds) := D.d * (D.M / D.l^3 / D.d^2 * (1+D.M))

lemma switchCost_pos (D : Bounds) : 0 < D.switchCost := by
  have := D.Mp
  have := D.lp
  have := D.dp
  unfold switchCost
  positivity

variable {D : Bounds} {P S U : FiniteLaw}

lemma switch_average (r : D.Row q P S U) (hδ : 0 < δ) (ht : 0 ≤ t) :
    D.d * S.E (fun s => U.E (fun u =>
      (t+δ)*(b D.d q s u t ^ 2*(W D.d P (B D.d q s u t)/(B D.d q s u t+δ))) -
        b D.d q s u t * W D.d P (B D.d q s u t))) ≤ δ*D.switchCost := by
  have hd := D.dp
  have hl := D.lp
  have hm := D.Mp
  have hq := hl.trans_le r.low
  rw [switchCost, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (S.le fun s hs => ?_) hd.le
  let c := δ*(D.M/D.l^3/D.d^2)
  have pc : 0 ≤ c := by unfold c; positivity
  refine le_trans (U.mono (g := fun u => c*(1+u^4)) fun u hu => ?_) ?_
  · have bp := B_nonneg hd hq hs hu ht
    have bw := (B_le hd hq hs hu ht).trans (div_le_div_of_nonneg_left hu hl r.low)
    have v := (W_le hd P bp).trans r.mark.upper
    have w : u^3 ≤ 1+u^4 := by
      rcases le_total u 1 with h | h
      · exact (pow_le_one₀ hu h).trans (le_add_of_nonneg_right (by positivity))
      · exact (pow_le_pow_right₀ h (by decide : 3 ≤ 4)).trans (le_add_of_nonneg_left zero_le_one)
    refine (switch_excess hd hq hs hu ht hδ (W_nonneg _ _ _)).trans ?_
    calc
      _ ≤ δ*D.M*(u/D.l)^3/D.d^2 := by gcongr
      _ = c*u^3 := by unfold c; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left w pc
  · rw [U.mul, U.add, U.const, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add_right r.right.fourth _) pc

end Bounds
end SparseLaw.MessageLaw
