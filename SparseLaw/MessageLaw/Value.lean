module

public import SparseLaw.MessageLaw.Tail
public import SparseLaw.MessageLaw.Pin
public import SparseLaw.MessageLaw.Weight

@[expose] public section


/-! # A positive linear reserve in the bound for test derivatives

For large inputs the linear term contracts by itself. On the remaining
compact set subtract the same derivative at zero for both types. -/

noncomputable section
namespace SparseLaw.MessageLaw
open FiniteLaw

variable {d q t β : ℝ} {P S U : FiniteLaw}

lemma K_value (d q : ℝ) (P S U : FiniteLaw) (β t : ℝ) :
    K d q S U (value d P β) (value d P β) t =
      K d q S U (W d P) (W d P) t + β*K d q S U linear linear t := by
  unfold K
  rw [mul_left_comm β, ← mul_add, ← S.mul β, ← S.add]
  congr 1
  refine S.congr fun s _ => ?_
  rw [← U.mul, ← U.add]
  exact U.congr fun u _ => by unfold value; ring

lemma K_abs {f g v : ℝ → ℝ} (hd : 0 < d) (hq : 0 < q) (ht : 0 ≤ t)
    (hf : ∀ x, 0 ≤ x → |f x| ≤ v x) (hg : ∀ x, 0 ≤ x → |g x| ≤ v x) :
    |K d q S U f g t| ≤ K d q S U v v t := by
  unfold K
  rw [abs_mul, abs_of_pos hd]
  refine mul_le_mul_of_nonneg_left (S.abs_le fun s hs => U.abs_le fun u hu => ?_) hd.le
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (a_nonneg hd hq s u t)]
    exact mul_le_mul_of_nonneg_left (hf _ (A_nonneg hd hq hs hu ht)) (a_nonneg hd hq s u t)
  · rw [abs_mul, abs_of_nonneg (b_nonneg hd q s u t)]
    exact mul_le_mul_of_nonneg_left (hg _ (B_nonneg hd hq hs hu ht)) (b_nonneg hd q s u t)

namespace Bounds

variable {D : Bounds} {N : ℝ} {J : Jet}

lemma Mark.value_le (h : D.Mark P) (hβ : β ≤ 1) (ht : 0 ≤ t) :
    value D.d P β t ≤ (D.M+1)*linear t := by
  unfold value linear
  have u := (W_le D.dp P ht).trans h.upper
  linarith only [u, mul_nonneg D.Mp.le ht, mul_le_mul_of_nonneg_right hβ
    (by positivity : 0 ≤ 1+t)]

private lemma near_zero (h : D.Mark P) (hβ : 0 ≤ β)
    (hj : J.Controls (value D.d P β) (fun _ => N))
    (ht : 0 ≤ t) (small : (N+2/D.d*D.M)*t ≤ D.c/2) :
    |J.slope t - J.slope 0| + D.c/2 ≤ value D.d P β t := by
  have H := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t)
    (f := J.slope) (f' := J.curv) (C := N)
    (fun y hy => (J.second y hy.1).hasDerivWithinAt)
    (fun y hy => by rw [Real.norm_eq_abs]; exact (hj y hy.1).2) t ⟨ht, le_rfl⟩
  have w := h.lip ht (le_refl 0)
  rw [sub_zero, abs_of_nonneg ht] at w
  rw [Real.norm_eq_abs, sub_zero] at H
  unfold value linear
  linarith only [H, (abs_le.mp w).1, small, h.initial, mul_nonneg hβ
    (by positivity : 0 ≤ 1+t)]

/-- Fix the curvature budget first. Only one distant level `H` of each
input distribution is then needed for a uniform bound on the slope. -/
theorem slope_gap (D : Bounds) (hN : 0 < N) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ m : ℝ, 0 < m → ∃ β η ε γ : ℝ,
      0 < β ∧ β ≤ 1 ∧ 0 < ε ∧ 0 < γ ∧
      ∀ {q : ℝ} {P S U : FiniteLaw}, D.Row q P S U →
        Subinvariant D.d q ε P S U → Large H m S → Large H m U →
        ∀ (F G : Jet) (o : Bool),
          F.Controls (value D.d P β) (fun _ => N) →
          G.Controls (value D.d P β) (fun _ => N) →
          ∀ t : ℝ, 0 ≤ t →
            |K D.d q S U F.slope G.slope t - η*(if o then F.slope 0 else G.slope 0)| ≤
              value D.d P β t - γ*linear t := by
  have hm := D.Mp
  have hd := D.dp
  have hc := D.hc
  let r := (D.c/2)/(N+2/D.d*D.M)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨H,hH,pin⟩ := D.pin_mass hr
  refine ⟨H,hH,?_⟩
  intro m m0
  obtain ⟨T₀,θ,C,hT₀,hθ,hθ',hC,tail⟩ := D.tail
  let scale := min 1 (D.c/8/C)
  have hscale : 0 < scale := lt_min one_pos (by positivity)
  have hscale' : scale ≤ 1 := min_le_left _ _
  have paid := (le_div_iff₀ hC).mp (show scale ≤ D.c/8/C from min_le_right _ _)
  let T := max T₀ (2*(D.M+2)/(scale*(1-θ)))
  have top : T₀ ≤ T := le_max_left _ _
  have hT := hT₀.trans top
  have hT' := zero_lt_one.trans_le hT
  have gap := sub_pos.mpr hθ'
  have prod := mul_pos hscale gap
  have huge := (div_le_iff₀ prod).mp
    (show 2*(D.M+2)/(scale*(1-θ)) ≤ T from le_max_right _ _)
  obtain ⟨η,hη,hη',mass⟩ := pin m T m0 hT
  let β := η*scale
  have hβ := mul_pos hη hscale
  have hβ' : β ≤ 1 := (mul_le_of_le_one_left hscale.le hη').trans hscale'
  let ε := η*(D.c/8)
  let γ := min (η*(D.c/4)/linear T) (β*(1-θ)/2)
  have hε : 0 < ε := by unfold ε; positivity
  have hγ : 0 < γ := lt_min (by unfold linear; positivity) (by unfold β; positivity)
  refine ⟨β,η,ε,γ,hβ,hβ',hε,hγ,?_⟩
  intro q P S U row sub largeS largeU F G o hF hG t ht
  have f := fun x hx => (hF x hx).1
  have g := fun x hx => (hG x hx).1
  have hq := D.lp.trans_le row.low
  obtain ⟨cst,-,far⟩ := tail row t ht
  rcases le_total t T with small | big
  · have save := pin_saving hd hq ht hη.le (show 0 ≤ D.c/2 by positivity) o
      (mass row largeS largeU t ht small o) f g
      (fun x hx hx' => by
        have nx := (le_div_iff₀ (by positivity : 0 < N+2/D.d*D.M)).mp hx'
        rw [mul_comm] at nx
        cases o
        · exact near_zero row.mark hβ.le hG hx nx
        · exact near_zero row.mark hβ.le hF hx nx)
    refine save.trans ?_
    rw [K_value, value]
    have g₁ := (le_div_iff₀ (by unfold linear; positivity : 0 < linear T)).mp
      (show γ ≤ η*(D.c/4)/linear T from min_le_left _ _)
    have g₂ := (mul_le_mul_of_nonneg_left (show linear t ≤ linear T from
      add_le_add_right small _) hγ.le).trans g₁
    unfold β ε at *
    linarith only [g₂, sub t ht, mul_le_mul_of_nonneg_left cst (mul_pos hη hscale).le,
      mul_le_mul_of_nonneg_left paid hη.le]
  · refine (abs_sub _ _).trans (le_trans (add_le_add
      (K_abs hd hq ht f g) (le_refl _)) ?_)
    have bound : |if o then F.slope 0 else G.slope 0| ≤ D.M+1 := by
      have b : value D.d P β 0 ≤ D.M+1 := by simpa [linear] using row.mark.value_le hβ' (le_refl 0)
      cases o
      · exact (g _ le_rfl).trans b
      · exact (f _ le_rfl).trans b
    have L : 0 ≤ linear t := by unfold linear; positivity
    have gt : T ≤ linear t := by unfold linear; linarith
    have far' := (far (top.trans big)).1
    have absorb := mul_le_mul_of_nonneg_left (huge.trans (mul_le_mul_of_nonneg_right gt prod.le)) hη.le
    have smallG := mul_le_mul_of_nonneg_right
      (show γ ≤ β*(1-θ)/2 from min_le_right _ _) L
    have e : ε ≤ η := mul_le_of_le_one_right hη.le (by linarith [D.hc'])
    rw [K_value, abs_mul, abs_of_pos hη, value]
    unfold β at *
    linarith only [sub t ht, e, absorb, smallG, mul_le_mul_of_nonneg_left far' (mul_pos hη hscale).le,
      mul_le_mul_of_nonneg_left bound hη.le]

end Bounds
end SparseLaw.MessageLaw
