module

public import SparseLaw.Slope.Box
public import SparseLaw.Slope.Price
public import SparseLaw.Slope.Values
public import SparseLaw.Slope.Input

@[expose] public section


/-! # Local stability of rounded positive-width laws -/

noncomputable section
namespace SparseLaw.Slope
open MessageLaw
open scoped NNReal

namespace Box
variable {d : ℝ≥0} {l u : ℝ} (B : Box d l u)

private lemma parameters :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {n : ℕ} (L T : ListParams n), L.d = d → T.d = d →
      L.v ≤ 1 → T.v ≤ 1 → ∀ Q : FiniteLaw, Q.E (fun x => x^4) ≤ B.M →
      ∀ {q t : ℝ}, l ≤ q → l ≤ t → ∀ J : Jet, J.Bound B.hi →
      |priceMap J (base T Q) t - priceMap J (base L Q) q| ≤
        K * (|q-t| + |L.v-T.v|) := by
  obtain ⟨A,ha,shift⟩ := base_vary d B.M B.hd B.hM
  obtain ⟨D,hd,compare⟩ := values_bound B.hd B.lp B.hC B.hip
  obtain ⟨F,hf,price⟩ := price_taylor B.lp (show 1 ≤ 1+B.C by linarith [B.hC]) B.hip
  have ad : 0 ≤ 2*D*A := by positivity
  refine ⟨F+2*D*A, by linarith, ?_⟩
  intro n L T hL hT hv hw Q hQ q t hq ht J hJ
  have zero : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have s := (B.input L hL hv Q Q hQ hQ 0 zero).1
  have r := (B.input T hT hw Q Q hQ hQ 0 zero).1
  obtain ⟨a,_,hp⟩ := price J hJ (base L Q) (lower_moment (by decide : 2 ≤ 4) s)
    t ht (priceMap J (base L Q)) (by simp)
  have c := (compare ht s s r r hJ hJ le_rfl (show Values 0 J J by
    intro x _; simp)).2.2.1
  rw [abs_sub_comm]
  refine (abs_sub_le _ (priceMap J (base L Q) t) _).trans ?_
  refine (add_le_add (hp q hq).2 c).trans ?_
  have b := mul_le_mul_of_nonneg_left (shift L T hL hT hv hw Q hQ)
    (show 0 ≤ D by linarith)
  linarith only [b, mul_nonneg ad (abs_nonneg (q-t)),
    mul_nonneg (show 0 ≤ F by linarith) (abs_nonneg (L.v-T.v))]

/-- Within the contraction radius, rounding costs only one inverse list length. -/
theorem local_lip :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ}, B.n₀ ≤ n → ∀ {q t v w : ℝ},
      q ∈ Set.Icc l u → t ∈ Set.Icc l u → v ∈ Set.Ioc 0 B.v₀ → w ∈ Set.Ioc 0 B.v₀ →
      disc (law d n q v) (law d n t w) ≤ B.r →
      disc (law d n q v) (law d n t w) ≤ C*(|q-t| + |v-w| + 1/n) := by
  obtain ⟨K,hK,param⟩ := B.parameters
  let A := K + 2*B.hi*B.M
  refine ⟨max 1 (A/(1-B.ρ)/B.lo), le_max_left _ _, ?_⟩
  intro n hn q t v w hq ht hv hw near
  let L := B.slots hn v hv.1
  let T := B.slots hn w hw.1
  let P := law d n q v
  let Q := law d n t w
  have qp := B.lp.trans_le hq.1
  have tp := B.lp.trans_le ht.1
  obtain ⟨_,_,_,ep,_,ball,contract⟩ := B.estimate hn hq hv L rfl rfl qp
  obtain ⟨_,mQ,_,eqn,_,_⟩ := B.estimate hn ht hw T rfl rfl tp
  let W := Weighted Q P ball.u ball.w
  let τ := |q-t| + |v-w|
  have step : W ≤ B.ρ*W + A*(τ + 1/n) := by
    apply ball.env.weighted_le
    intro J hJ
    have hj := ball.bound hJ
    obtain ⟨s,hs,change⟩ := update_change L P Q qp J
    have hc := ball.env.test_le Q P (contract Q mQ near s hs J hJ)
    rw [action_scale, abs_mul, abs_of_pos (inv_pos.mpr B.ρp), inv_mul_le_iff₀ B.ρp] at hc
    have ins : |priceMap J (base L Q) q - priceMap J (base L P) q| ≤ B.ρ*W :=
      (congrArg abs change).trans_le hc
    have move : |priceMap J (base T Q) t - priceMap J (base L Q) q| ≤ K*τ :=
      param L T rfl rfl (hv.2.trans B.vt) (hw.2.trans B.vt) Q mQ hq.1 ht.1 J hj
    have left : |Q.E J.val - priceMap J (base T Q) t| ≤ B.hi*(B.M/n) := by
      rw [abs_sub_comm]
      exact (action_le B.hip hj).trans (mul_le_mul_of_nonneg_left eqn B.hip.le)
    have right : |priceMap J (base L P) q - P.E J.val| ≤ B.hi*(B.M/n) :=
      (action_le B.hip hj).trans (mul_le_mul_of_nonneg_left ep B.hip.le)
    unfold action
    refine (abs_sub_le _ (priceMap J (base T Q) t) _).trans ?_
    refine (add_le_add left ((abs_sub_le _ (priceMap J (base L Q) q) _).trans
      (add_le_add move ((abs_sub_le _ (priceMap J (base L P) q) _).trans
        (add_le_add ins right))))).trans ?_
    have hτ : 0 ≤ τ := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have extra := mul_nonneg (mul_nonneg B.hip.le (zero_le_one.trans B.hM)) hτ
    dsimp only [A]
    simp only [div_eq_mul_inv]
    linarith only [extra, mul_nonneg (zero_le_one.trans hK) (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))]
  have bound : W ≤ A*(τ + 1/n)/(1-B.ρ) :=
    (le_div_iff₀ (sub_pos.mpr B.ρlt)).mpr (by linarith only [step])
  rw [disc_comm]
  refine (ball.env.disc_le_weighted Q P).trans ?_
  refine (div_le_div_of_nonneg_right bound B.lop.le).trans ?_
  rw [mul_div_right_comm, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold τ; positivity)

end Box
end SparseLaw.Slope
