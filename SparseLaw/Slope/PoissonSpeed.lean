module

public import SparseLaw.Slope.AxisWindow

@[expose] public section


/-! # Exact inward derivatives for the geometric shift and fixed lists

The same logarithm occurs with offset zero in the length multiplier
and with offset UV in the branching denominator. -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Slightly Length

def price (e x : ℝ) := 1-e*x
def slope (e v x : ℝ) := e/(price e x+v)
def jet (n : ℕ) (e v x : ℝ) := (n.factorial : ℝ)*slope e v x^(n+1)
variable {e x v : ℝ}

lemma slope_deriv (p : 0 < price e x+v) :
    HasDerivAt (slope e v) (slope e v x ^ 2) x := by
  have d := (hasDerivAt_const x e).div ((((hasDerivAt_id' x).const_mul e).const_sub 1).add_const v) p.ne'
  unfold slope price
  convert d using 1
  rw [div_pow]
  ring

lemma jet_deriv (n : ℕ) (p : 0 < price e x+v) :
    HasDerivAt (jet n e v) (jet (n+1) e v x) x := by
  unfold jet
  convert ((slope_deriv p).pow (n+1)).const_mul (n.factorial:ℝ) using 1
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
  ring

lemma log_deriv (p : 0 < price e x+v) :
    HasDerivAt (fun y => -log (price e y+v)) (jet 0 e v x) x := by
  simpa [jet,slope,price,neg_div,Pi.neg_def] using (((((hasDerivAt_id' x).const_mul e).const_sub 1).add_const v).log p.ne').neg

theorem log_jet (n : ℕ) (p : 0 < price e x+v) :
    iteratedDeriv (n+1) (fun y => -log (price e y+v)) x = jet n e v x := by
  induction n generalizing x with
  | zero => simpa using (log_deriv p).deriv
  | succ n ih =>
    have c : Continuous (fun y => price e y+v) := by unfold price; fun_prop
    rw [iteratedDeriv_succ]
    exact ((jet_deriv n p).congr_of_eventuallyEq
      ((c.continuousAt.eventually (lt_mem_nhds p)).mono fun _ h => ih h)).deriv

def shift (d r s x : ℝ) := log (factor r (d*price (d-1) x) s)
def output (d r s U V x : ℝ) :=
  shift d r s x + log U - log (price (d-1) x+U*V)

variable {d r s U V : ℝ}

lemma shift_eq (h : 1 < d) (p : 0 < price (d-1) x) :
    shift d r s x = (index r s:ℝ)*(-log d + -log (price (d-1) x+0)) := by
  rw [shift,factor,log_pow,log_inv,log_mul (zero_lt_one.trans h).ne' p.ne',add_zero]
  ring

theorem output_jet (h : 1 < d) (p : 0 < price (d-1) x) (a : 0 ≤ U*V) (n : ℕ) :
    iteratedDeriv (n+1) (output d r s U V) x =
      (index r s:ℝ)*jet n (d-1) 0 x + jet n (d-1) (U*V) x := by
  induction n generalizing x with
  | zero =>
    have c : Continuous (price (d-1)) := by unfold price; fun_prop
    have t := ((((log_deriv (show 0 < price (d-1) x+0 by simpa)).const_add (-log d)).const_mul
      (index r s:ℝ)).add_const (log U)).add (log_deriv (add_pos_of_pos_of_nonneg p a))
    rw [iteratedDeriv_one]
    apply HasDerivAt.deriv
    refine t.congr_of_eventuallyEq ?_
    filter_upwards [c.continuousAt.eventually (lt_mem_nhds p)] with y b
    simp only [output,shift_eq h b,sub_eq_add_neg,Pi.add_apply]
  | succ n ih =>
    have c : Continuous (price (d-1)) := by unfold price; fun_prop
    rw [iteratedDeriv_succ]
    have t := ((jet_deriv n (show 0 < price (d-1) x+0 by simpa)).const_mul
      (index r s:ℝ)).add (jet_deriv n (add_pos_of_pos_of_nonneg p a))
    exact (t.congr_of_eventuallyEq
      ((c.continuousAt.eventually (lt_mem_nhds p)).mono fun _ b => ih b)).deriv

end SparseLaw.Slope.LogInsert.Inward
