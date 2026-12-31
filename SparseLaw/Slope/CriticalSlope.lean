module

public import SparseLaw.Slope.CriticalRead

@[expose] public section


/-! # The limit of the first derivative in the positive window -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival.Critical
open Stationary PoissonLaw LogInsert Segment Slightly

variable {x : ℝ} (P : Critical x)

theorem scaled_pay (k : ℕ → C1)
    (h : ∀ n, (P.b n).probe.system 1 (k n) = (P.b n).probe.forcing) :
    Tendsto (fun n => (∫ z, pay (k n).val (P.p n) z ∂(P.b n).pair) / P.ε n)
      atTop (𝓝 (-(2*average P.pos))) := by
  let b := fun n => ‖((P.selected n).shortResponse (k n)).val‖
  let K := ‖(response P.pos).val‖
  have B : Tendsto b atTop (𝓝 K) := (P.response_values k h).norm
  have J := (P.ratio.mul P.s_limit).mul ((B.const_add 1).div P.q_limit one_ne_zero)
  simp only [mul_zero,zero_mul] at J
  let M (n : ℕ) := ∫ v, (k n).val v ∂(logLaw (P.z n) : Measure ℝ)
  let A (n : ℕ) := ∫ z, pay (k n).val (P.p n) z ∂(P.b n).pair
  have e : Tendsto (fun n => A n/P.ε n + P.s n/P.ε n*M n/(P.p n:ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ J
    intro n
    have p := P.eps n
    have q := (P.p n).2.1
    have s := P.spos n
    rw [Real.norm_eq_abs,show A n/P.ε n + P.s n/P.ε n*M n/(P.p n:ℝ) =
      (A n + P.s n*M n/(P.p n:ℝ))/P.ε n by field_simp,
      abs_div,abs_of_pos p]
    refine (div_le_div_of_nonneg_right (P.payoff n (k n).val) p.le).trans ?_
    have z := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (add_le_add (le_refl (1:ℝ)) (recover_norm (P.selected n) (k n))) q.le)
      (sq_nonneg (P.s n))
    exact (div_le_div_of_nonneg_right z p.le).trans_eq (by simp only [b,Pi.div_apply]; ring)
  have t := (P.ratio.mul (P.mean_limit k h)).div P.q_limit one_ne_zero
  simpa only [Pi.div_apply,zero_sub,div_one,add_sub_cancel_right,M,A] using! e.sub t

theorem slope_limit (F : ℕ → ℝ → ℝ)
    (h : ∀ n, Matches (P.hd n) (F n)) :
    Tendsto (fun n => deriv (F n) (P.p n)/P.ε n) atTop (𝓝 (-(2*average P.pos))) := by
  choose k e g using fun n => derivative (P.hd n) (P.p n) (h n)
  exact (P.scaled_pay k e).congr fun n => by rw [(g n).deriv]; rfl

end SparseLaw.Slope.Survival.Critical
