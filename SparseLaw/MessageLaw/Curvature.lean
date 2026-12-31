module

public import SparseLaw.MessageLaw.Switch
public import SparseLaw.MessageLaw.Gain
public import SparseLaw.MessageLaw.Tail

@[expose] public section


/-! # One curvature weight for both directions of the response -/

noncomputable section
namespace SparseLaw.MessageLaw
open FiniteLaw

variable {d q t δ c ε κ : ℝ} {P S U : FiniteLaw}

lemma K₂_scale (d q : ℝ) (S U : FiniteLaw) (w : ℝ → ℝ) (c t : ℝ) :
    K₂ d q S U (fun x => c*w x) t = c*K₂ d q S U w t := by
  unfold K₂
  rw [mul_left_comm c, ← S.mul c]
  congr 1
  refine S.congr fun s _ => ?_
  rw [← U.mul]
  exact U.congr fun u _ => by ring

lemma K₂_weight (d q : ℝ) (P S U : FiniteLaw) (δ c t : ℝ) :
    K₂ d q S U (weight d P δ c) t =
      K₂ d q S U (fun x => W d P x / (x+δ)) t + c*K₂ d q S U (fun _ => 1) t := by
  rw [← K₂_scale]
  simp only [K₂, weight, mul_one, mul_add, U.add, S.add]
  ring

namespace Bounds

variable {D : Bounds}

private def saving (d q : ℝ) (P S U : FiniteLaw) (δ t : ℝ) :=
  d * S.E (fun s => U.E (fun u =>
    a d q s u t * W d P (A d q s u t) -
    (t+δ)*(a d q s u t ^ 2*(W d P (A d q s u t)/(A d q s u t+δ)))))

private lemma saving_nonneg (r : D.Row q P S U) (hδ : 0 < δ) (ht : 0 ≤ t) :
    0 ≤ saving D.d q P S U δ t :=
  mul_nonneg D.dp.le (S.nonneg fun _ hs => U.nonneg fun _ hu =>
    gain_nonneg D.dp (D.lp.trans_le r.low)
      (D.gain.trans_le (mul_le_mul_of_nonneg_left r.low D.dp.le)) hs hu ht hδ (W_nonneg _ _ _))

private lemma compare (r : D.Row q P S U) (h : Subinvariant D.d q ε P S U)
    (hδ : 0 < δ) (ht : 0 ≤ t) :
    (t+δ) * (K₂ D.d q S U (weight D.d P δ c) t - weight D.d P δ c t) ≤
      ε + δ*D.switchCost - saving D.d q P S U δ t +
        (t+δ)*c*(K₂ D.d q S U (fun _ => 1) t - 1) := by
  have b := D.switch_average r hδ ht
  have k := h t ht
  rw [K₂_weight, weight, mul_sub, mul_add (t+δ) (_ / _) c, mul_div_cancel₀ _ (by positivity)]
  simp only [K₂, K, saving, U.add, S.add, U.sub, S.sub, U.mul, S.mul] at b k ⊢
  linarith only [b, k]

/-- The curvature contraction is strict by a constant, even at a mark of zero. -/
theorem curvature (D : Bounds) :
    ∃ δ c ε κ : ℝ, 0 < δ ∧ 0 < c ∧ 0 < ε ∧ 0 < κ ∧
      ∀ {q : ℝ} {P S U : FiniteLaw}, D.Row q P S U →
        Subinvariant D.d q ε P S U → ∀ t, 0 ≤ t →
          K₂ D.d q S U (weight D.d P δ c) t ≤ weight D.d P δ c t - κ := by
  obtain ⟨T,θ,C,hT,_,hθ,hC,tail⟩ := D.tail
  obtain ⟨g,hg,gain⟩ := D.gain_compact hT
  have hT0 := zero_lt_one.trans_le hT
  let c := g/(4*(T+1)*C)
  have hc : 0 < c := by unfold c; positivity
  let κ := min (g/(4*(T+1))) (c*(1-θ)/2)
  have hκ : 0 < κ := lt_min (by positivity) (by have := sub_pos.mpr hθ; positivity)
  let ε := min (g/4) (κ/2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  let δ := min 1 (ε/D.switchCost)
  have hδ : 0 < δ := lt_min one_pos (div_pos hε D.switchCost_pos)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have cost : δ*D.switchCost ≤ ε := (le_div_iff₀ D.switchCost_pos).mp (min_le_right _ _)
  refine ⟨δ,c,ε,κ,hδ,hc,hε,hκ,?_⟩
  intro q P S U r h t ht
  have p := add_pos_of_nonneg_of_pos ht hδ
  have H := compare (c := c) r h hδ ht
  obtain ⟨-,unit,large⟩ := tail r t ht
  rcases le_total t T with h | h
  · have a : g ≤ saving D.d q P S U δ t := gain r hδ hδ1 ht h
    have b : (t+δ)*c*(K₂ D.d q S U (fun _ => 1) t-1) ≤ g/4 := by
      refine le_trans (mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans unit)
        (mul_pos p hc).le) ?_
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (add_le_add h hδ1) hc.le) hC.le).trans_eq ?_
      unfold c
      field_simp
    have k : κ*(t+δ) ≤ g/4 := by
      refine (mul_le_mul_of_nonneg_left (add_le_add h hδ1) hκ.le).trans ?_
      have z := (le_div_iff₀ (by positivity : 0 < 4*(T+1))).mp
        (show κ ≤ g/(4*(T+1)) from min_le_left _ _)
      linarith
    apply le_of_mul_le_mul_left _ p
    linarith only [H,cost,a,b,k,show ε ≤ g/4 from min_le_left _ _]
  · have k : 2*κ ≤ c*(1-θ) := by linarith [show κ ≤ c*(1-θ)/2 from min_le_right _ _]
    have b := mul_le_mul_of_nonneg_left (large h).2 (mul_pos p hc).le
    apply le_of_mul_le_mul_left _ p
    linarith only [H,cost,b,saving_nonneg r hδ ht,mul_le_mul_of_nonneg_left k p.le,
      show ε ≤ κ/2 from min_le_right _ _,le_mul_of_one_le_right hκ.le
        (show 1 ≤ t+δ by linarith)]

end Bounds
end SparseLaw.MessageLaw
