module

public import SparseLaw.Slope.PoissonMixedTest

@[expose] public section


/-! # A single integrable bound for all marked lists near degree one -/
open MeasureTheory Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Slightly Chart Length

lemma ratio_nn {a : ℝ} (p : 0 ≤ a) (n : ℕ) : 0 ≤ ratioCost a n := by
  induction n with
  | zero => exact p
  | succ n ih => rw [ratioCost]; positivity

lemma chain_nn {M : ℝ} (n : ℕ) : 0 ≤ chainCost M n := by
  cases n <;> rw [chainCost] <;> positivity

lemma chain_scale {M C t : ℝ} (h : 0 ≤ M) (b : M ≤ C*t) (p : 1 ≤ t) (n : ℕ) :
    chainCost M n ≤ chainCost C n*t^n := by
  induction n with
  | zero => simp [chainCost]
  | succ n ih =>
    rw [chainCost,chainCost]
    have a := one_le_pow₀ p (n := n+1)
    refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) a) ?_
    have k := mul_le_mul ih b h ((chain_nn _).trans ih)
    refine (mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ (2:ℝ)^n)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans a))
    rw [pow_succ]
    ring

def major (n : ℕ) (C s : ℝ) := 2^n*(chainCost C n*C)*(s+1)^(n+1)

lemma major_int (n : ℕ) (C : ℝ) : Integrable (major n C) expo := by
  unfold major
  apply Integrable.const_mul
  simp_rw [add_pow]
  exact integrable_finsetSum _ (fun i _ => (((expo_pow i).1.mul_const _).mul_const _))

def budget (n : ℕ) (D : ℝ) :=
  D*ratioCost 1 n + (ratioCost 1 n + ratioCost (2^(n+1)) n)

theorem major_bound {d B q r s D : ℝ} (h : 1 < d) (b : 0 < B) (p : 0 < q)
    (i : 0 < r) (j : r < 1) (m : 0 < s) (a : (d-1)/(1-r)/B/q ≤ D) (n : ℕ) :
    let M := logCost n d B q r s
    2^n*(chainCost M n*M) ≤ major n (budget n D) s := by
  have l := sub_pos.mpr j
  have e := sub_pos.mpr h
  have z : (index r s:ℝ) ≤ s/(1-r) :=
    (Nat.floor_le (div_pos m (neg_pos.mpr (log_neg i j))).le).trans
      (div_le_div_of_nonneg_left m.le l (by linarith [log_le_sub_one_of_pos i]))
  have w : |(index r s:ℝ)*((d-1)/B)/q| ≤ D*s := by
    rw [abs_of_nonneg (by positivity)]
    refine ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right z
      (by positivity : 0 ≤ (d-1)/B)) p.le)).trans ?_
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right a m.le)
  have u := ratio_nn zero_le_one n
  have v := ratio_nn (by positivity : 0 ≤ (2:ℝ)^(n+1)) n
  have dp : 0 ≤ D := (by positivity : 0 ≤ (d-1)/(1-r)/B/q).trans a
  have g : 0 ≤ logCost n d B q r s := by unfold logCost lengthCost; positivity
  have k : logCost n d B q r s ≤ budget n D*(s+1) := by
    unfold logCost budget lengthCost
    linarith only [mul_le_mul_of_nonneg_right w u,mul_nonneg dp u,mul_nonneg u m.le,mul_nonneg v m.le]
  have y := chain_scale g k (by linarith) n
  exact (mul_le_mul_of_nonneg_left (mul_le_mul y k g ((chain_nn _).trans y))
    (by positivity : 0 ≤ (2:ℝ)^n)).trans_eq (by unfold major; rw [pow_succ]; ring)

end SparseLaw.Slope.LogInsert.Inward
