module

public import SparseLaw.Slope.SkippedError
public import SparseLaw.Slope.CriticalGap

@[expose] public section


/-! # The two one-mark masses and the scaled log multiplier -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Critical
open PoissonLaw Slightly LogInsert
variable {x : ℝ} (P : Critical x)

def r (n : ℕ) := skipProb (P.d n) (P.s n)
lemma surv (n : ℕ) : P.s n = 1 - exp (-(P.d n * P.s n)) :=
  (P.split n).survival (P.b n).law (P.b n).dp (P.b n).hq

def lists (n : ℕ) (y : RealLaw) (h : ∀ᵐ t ∂y.law, 0 < t) : Lists :=
  ⟨P.d n,P.p n,P.s n,P.hd n,(P.p n).2.1,P.spos n,P.surv n,y,h⟩

def selected (n : ℕ) := P.lists n (P.z n) (P.split n).active

lemma r_limit : Tendsto P.r atTop (𝓝 1) := by
  simpa using! P.degree.mul ((P.s_limit.const_sub 1).pow 2)

lemma branch_gap : Tendsto (fun n => (1-P.r n)/P.ε n) atTop (𝓝 3) := by
  have g := ((P.degree.mul P.ratio).mul (P.s_limit.const_sub 2)).sub_const 1
  norm_num at g
  refine g.congr fun n => ?_
  have j := P.eps n
  unfold ε r skipProb at *
  field_simp
  ring

lemma scaled : Tendsto (fun n => (P.selected n).scale * P.s n) atTop (𝓝 (2/3)) := by
  have g := (P.degree.mul P.ratio).div P.branch_gap (by norm_num)
  rw [one_mul] at g
  refine g.congr fun n => ?_
  change (P.d n:ℝ) * (P.s n / P.ε n) / ((1-P.r n)/P.ε n) =
    (P.d n:ℝ) / (1-P.r n)*P.s n
  have h : 0 < 1-P.r n := sub_pos.mpr (P.selected n).lt
  have e := P.eps n
  field_simp

lemma weight_limit : Tendsto (fun n => (P.selected n).w) atTop (𝓝 (2/3)) := by
  have g := (P.scaled.mul P.degree).mul ((P.s_limit.const_sub 1).pow 2)
  norm_num at g
  refine g.congr fun n => ?_
  change (P.selected n).scale * P.s n * (P.d n:ℝ) * (1-P.s n)^2 =
    (P.selected n).scale * ((1-P.s n)^2 * ((P.d n:ℝ)*P.s n))
  ring

lemma total_limit : Tendsto (fun n => (P.selected n).total) atTop (𝓝 (4/3)) := by
  have g := P.scaled.mul (P.s_limit.const_sub 2)
  norm_num at g
  refine g.congr fun n => ?_
  change (P.selected n).scale * P.s n * (2-P.s n) = (P.selected n).scale * (1-(1-P.s n)^2)
  ring

lemma error_limit : Tendsto (fun n => (P.selected n).error) atTop (𝓝 0) := by
  have g := (P.total_limit.sub (P.weight_limit.const_mul 2)).add
    ((P.weight_limit.sub_const (2/3)).abs.const_mul 2)
  norm_num at g
  exact g

private lemma log_limit {f : ℕ → ℝ} {b : ℝ} (l : Tendsto f atTop (𝓝 1))
    (t : Tendsto (fun n => (f n-1)/P.ε n) atTop (𝓝 b)) :
    Tendsto (fun n => log (f n)/P.ε n) atTop (𝓝 b) := by
  have h := Real.hasDerivAt_log (one_ne_zero : (1:ℝ) ≠ 0)
  have g := (continuousAt_dslope_same.mpr h.differentiableAt).tendsto.comp l
  rw [dslope_same,h.deriv,inv_one] at g
  have a := g.mul t
  rw [one_mul] at a
  refine a.congr fun n => ?_
  have e := sub_smul_dslope log 1 (f n)
  rw [smul_eq_mul,log_one,sub_zero,mul_comm] at e
  simp only [Function.comp_apply,← mul_div_assoc,e]

lemma gain_limit_logs : Tendsto (fun n => logLaw (P.selected n).gain) atTop
    (𝓝 (logLaw (Cubic.lengthLaw (x-1)))) := by
  apply Length.limit (r := P.r) (t := fun n => (P.d n:ℝ)*(P.p n:ℝ))
    (fun n => (P.selected n).rp) (fun n => (P.selected n).lt) P.r_limit
  have d := P.degree.mul P.q_limit
  rw [one_mul] at d
  have b : Tendsto (fun n => (P.r n-1)/P.ε n) atTop (𝓝 (-3)) :=
    P.branch_gap.neg.congr fun n => by ring
  have h := (P.log_limit d P.dq).div (P.log_limit P.r_limit b) (by norm_num)
  rw [show (1-x)/(-3) = (x-1)/3 by ring] at h
  exact h.congr fun n => div_div_div_cancel_right₀ (P.eps n).ne' _ _

end SparseLaw.Slope.Survival.Critical
