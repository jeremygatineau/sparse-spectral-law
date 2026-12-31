module

public import SparseLaw.Slope.MovingResponse

@[expose] public section


/-! # The derivative with both degree and price varying

The integral at zero numerator is zero. Condition on a positive
numerator, then use weak convergence on the log axis. The error from
changing the response is bounded by its uniform value error divided
by a local positive lower bound for the price.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Stationary LogInsert LogInsert.Segment
variable {d : ℝ≥0} {D : ℕ → ℝ≥0} (hd : 1 < (d:ℝ)) (hD : ∀ n, 1 < (D n:ℝ))
    (L : Tendsto (fun n => (D n:ℝ)) atTop (𝓝 d))
    (x : Price) {y : ℕ → Price} (P : Tendsto (fun n => (y n:ℝ)) atTop (𝓝 (x:ℝ)))
include L P

lemma moving_trial :
    Tendsto (fun n => trial (y n) (inputs (hD n) (y n)) (numerator (hD n) (y n)))
      atTop (𝓝 (trial x (inputs hd x) (numerator hd x))) := by
  have I := input_limit (a := law hd x) (m := fun n => law (hD n) (y n)) (η := 0)
    (v := fun _ => 0) (zero_lt_one.trans hd) L tendsto_const_nhds (moving_law hd hD L x P)
  have N := log_limit (num_split hd x).active (varying_live_limit (num_split hd x)
    (fun n => num_split (hD n) (y n)) ((chi_limit hd hD L).const_sub 1) I)
  exact (ProbabilityMeasure.continuous_prod.tendsto _).comp
    (((continuous_diracProba.tendsto _).comp P).prodMk_nhds
      ((ProbabilityMeasure.continuous_prod.tendsto _).comp (I.prodMk_nhds N)))

lemma moving_eval {g : ℕ → Test} {k : Test} (V : Tendsto g atTop (𝓝 k)) :
    Tendsto (fun n => eval (hD n) (g n) (y n)) atTop (𝓝 (eval hd k x)) := by
  have h := half_pos x.2.1
  have j := P.eventually (lt_mem_nhds (half_lt_self x.2.1))
  have e {d : ℝ≥0} (hd : 1 < (d:ℝ)) (w : Price) (hw : (x:ℝ)/2 ≤ w) :
      eval hd k w = (1-chi d)*
      ∫ z, safeTest k h z ∂(trial w (inputs hd w) (numerator hd w) : Measure Triple) :=
    split_pay k h hw (base hd w).sum_nn (num_split hd w)
  have A : Tendsto (fun n => eval (hD n) k (y n)) atTop (𝓝 (eval hd k x)) := by
    rw [e hd x (half_lt_self x.2.1).le]
    have T := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (moving_trial hd hD L x P) (safeTest k h)
    refine (((chi_limit hd hD L).const_sub 1).mul T).congr' ?_
    filter_upwards [j] with n hn using (e _ _ hn.le).symm
  have B : Tendsto (fun n => eval (hD n) (g n) (y n)-eval (hD n) k (y n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun n => ‖g n-k‖/((x:ℝ)/2)) atTop (𝓝 0)
      from by simpa using (V.sub (tendsto_const_nhds (x := k))).norm.div_const ((x:ℝ)/2))
    filter_upwards [j] with n hn using eval_diff (hD n) k _ _ h hn.le
  simpa only [sub_add_cancel,zero_add] using B.add A

include hd hD in
theorem moving_derivative {F : ℝ → ℝ} {G : ℕ → ℝ → ℝ} (H : Matches hd F)
    (J : ∀ n, Matches (hD n) (G n)) :
    Tendsto (fun n => deriv (G n) (y n)) atTop (𝓝 (deriv F x)) := by
  choose f E T using fun n => derivative (hD n) (y n) (J n)
  obtain ⟨k,K,V⟩ := (base hd x).moving_response (fun n => base (hD n) (y n)) L P
    (live_spec hd x) (sub_lt_self _ (chi_spec hd).1.1) (fun n => live_spec (hD n) (y n))
    ((chi_limit hd hD L).const_sub 1) (moving_logs hd hD L x P) E
  rw [formula hd H x K]
  exact (moving_eval hd hD L x P V).congr fun n => (T n).deriv.symm

end SparseLaw.Slope.Survival
