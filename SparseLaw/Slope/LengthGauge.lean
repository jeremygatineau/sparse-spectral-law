module

public import SparseLaw.Slope.SkippedAction

@[expose] public section


/-! # Restore the independent length in the two drift limits

Scale the two sums and the inserted mark by 1/C and the price by
1/C². The two input coefficients stay fixed. Both output arguments
are multiplied by C, so the endpoint calculations for the original
kernel apply on every branch.
-/
open MeasureTheory Set Filter Topology Real
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Skipped

def gauge {M : ℝ} (p : 0 ≤ M) : Test :=
  C1.bounded (fun u => W M (exp u)) (continuous_iff_continuousAt.mpr
    fun u => (W_cont (exp_pos u).le _).comp continuous_exp.continuousAt) (1+M) fun u => by
      obtain ⟨m,h⟩ := W_bounds p (exp_pos u).le
      rw [Real.norm_of_nonneg (zero_le_one.trans m)]
      exact h

variable (P : Skipped) {M : ℝ} (p : 0 ≤ M) {z : Residual}

lemma rescale {d q S U t C : ℝ} (a : 0 < d) (b : 0 < q)
    (s : 0 ≤ S) (r : 0 ≤ U) (h : 0 < t) (k : 0 < C) (M : ℝ) :
    kernelW d (q/C^2) M (t/C) (S/C) (U/C) =
      same d q 1 S U t * W M (C*A d q 1 S U t) +
      cross d q 1 S U t * W M (C*B d q 1 S U t) := by
  have j : V d (S/C) (t/C) = V d S t / C := by unfold V; field_simp
  have l : Q d (q/C^2) 1 (S/C) (U/C) (t/C) = Q d q 1 S U t/C^2 := by
    unfold Q
    rw [j]
    field_simp
  have m : 0 < V d S t := by unfold V; positivity
  have n : 0 < Q d q 1 S U t := by unfold Q; positivity
  have x : V d S t/C/(Q d q 1 S U t/C^2) = C*(V d S t/Q d q 1 S U t) := by field_simp
  have y : U/C/(Q d q 1 S U t/C^2) = C*(U/Q d q 1 S U t) := by field_simp
  unfold kernelW same cross A B
  rw [l,j,x,y]
  congr 2 <;> field_simp

lemma eval_gauge (u : ℝ) (s : 0 ≤ z.1.1) (r : 0 ≤ z.1.2) (k : 0 < z.2) :
    P.eval 1 (gauge p) u z =
      kernelW P.d (P.q/z.2^2) M (exp u/z.2) (z.1.1/z.2) (z.1.2/z.2) := by
  have v (x : ℝ) (h : 0 < x) : gauge p (log x) = W M x := by
    change W M (exp (log x)) = _
    rw [exp_log h]
  have d := P.dp
  have q := P.qp
  simp only [rescale d q s r (exp_pos u) k,eval,c,b,x,y,pow_one]
  rw [v _ (by unfold A Q V; positivity)]
  rcases r.eq_or_lt with e|a
  · simp [cross,← e]
  rw [v _ (by unfold B Q V; positivity)]

lemma low_gauge (s : 0 ≤ z.1.1) (r : 0 ≤ z.1.2) (k : 0 < z.2) :
    Tendsto (fun u => P.eval 1 (gauge p) u z) atBot (𝓝 (if z.1.1 = 0 then 1 else 0)) := by
  have h : Tendsto (fun u => exp u/z.2) atBot (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_exp_atBot.div_const z.2,
      .of_forall fun u => div_pos (exp_pos _) k⟩
  simp_rw [P.eval_gauge p _ s r k]
  simpa only [Function.comp_def,div_eq_zero_iff,k.ne',or_false] using
    (kernelW_zero P.dp (div_pos P.qp (pow_pos k 2)) (div_nonneg s k.le)
      (div_nonneg r k.le) M).comp h

lemma high_gauge (s : 0 ≤ z.1.1) (r : 0 ≤ z.1.2) (k : 0 < z.2) :
    Tendsto (fun u => P.eval 1 (gauge p) u z) atTop (𝓝 (if z.1.2 = 0 then 1+M else 1)) := by
  have h := tendsto_exp_atTop.atTop_div_const k
  simp_rw [P.eval_gauge p _ s r k]
  simpa only [Function.comp_def,div_eq_zero_iff,k.ne',or_false] using
    (kernelW_top P.dp (div_pos P.qp (pow_pos k 2)) (div_nonneg s k.le)
      (div_nonneg r k.le) M).comp h

end SparseLaw.Slope.LogInsert.Skipped
