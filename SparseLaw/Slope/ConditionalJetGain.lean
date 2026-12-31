module

public import SparseLaw.Slope.ConditionalJetDirect
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section


/-! # Uniform derivatives of the geometric multiplier

The exponential damping absorbs every power of the skipped length.
A single binomial term gives a bound independent even of the label.
-/
open Set Finset
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet.Parameters
variable (P : Parameters) {w D : ℝ}

def jet (n : ℕ) (w : ℝ) (l : Label) :=
  ((l.2.2+1).ascFactorial n : ℝ) * (P.d*P.s)^n *
    ((P.d*(1-P.s*w))⁻¹)^(l.2.2+1+n)

lemma jet_zero : P.jet 0 w = P.gain w := by
  ext l
  simp [jet,gain]

lemma jet_deriv (q : 0 < P.d*(1-P.s*w)) (n : ℕ) (l : Label) :
    HasDerivAt (fun v => P.jet n v l) (P.jet (n+1) w l) w := by
  have h := (((hasDerivAt_id' w).const_mul P.s).const_sub 1).const_mul P.d
  have a := (h.inv q.ne').pow (l.2.2+1+n)
  refine (a.const_mul (((l.2.2+1).ascFactorial n : ℝ)*(P.d*P.s)^n)).congr_deriv ?_
  simp only [jet,Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    show l.2.2+1+n-1 = l.2.2+n by omega,show l.2.2+1+(n+1) = l.2.2+n+2 by omega,
    Pi.inv_apply,div_eq_mul_inv,← inv_pow]
  ring

lemma jet_bound (cap : P.d ≤ D) (hw : w ∈ Icc 0 (1/(8*D))) (n : ℕ) (l : Label) :
    |P.jet n w l| ≤ (n.factorial:ℝ) * (8*D/3)^n := by
  let q := P.d*(1-P.s*w)
  have dp := P.dp
  have Dp := dp.trans_le cap
  have s := P.hs
  have v := (purePower_bound P.hd cap s P.eq hw (le_refl 2)).1
  have t := (Agenda.root_bounds (ε := P.d-1) s (by simpa using P.eq)).2
  have q1 : 1 < q := by unfold q; linarith only [v,P.hd]
  have qp := zero_lt_one.trans q1
  have z := sub_pos.mpr q1
  have b : P.d*P.s ≤ (8*D/3)*(q-1) := by
    rw [show 8*D/3 = D*(8/3) by ring,mul_assoc]
    exact mul_le_mul cap (by unfold q; linarith) s.le Dp.le
  let R := l.2.2
  have bin : (q-1)^n * ((R+n).choose n : ℝ) ≤ q^(R+n) := by
    have e := single_le_sum (s := range (R+n+1))
      (f := fun j => (q-1)^j * (1:ℝ)^(R+n-j) * ((R+n).choose j : ℝ))
      (fun i _ => by positivity) (mem_range.mpr (by omega : n < R+n+1))
    rw [← add_pow,sub_add_cancel,one_pow,mul_one] at e
    exact e
  change |((R+1).ascFactorial n : ℝ) * (P.d*P.s)^n * (q⁻¹)^(R+1+n)| ≤ _
  rw [abs_of_nonneg (by positivity),inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    Nat.ascFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have h := pow_le_pow_left₀ (mul_nonneg dp.le s.le) b n
  rw [mul_pow (8*D/3)] at h
  have c := bin.trans (pow_le_pow_right₀ q1.le (by omega : R+n ≤ R+1+n))
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left h (show 0 ≤ (n.factorial:ℝ) * ((R+n).choose n : ℝ) by positivity)
    _ = n.factorial * (8*D/3)^n * ((q-1)^n * ((R+n).choose n : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left c (by positivity)

end SparseLaw.Slightly.ConditionalJet.Parameters
