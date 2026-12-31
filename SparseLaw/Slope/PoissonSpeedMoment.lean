module

public import SparseLaw.Slope.PoissonSpeed

@[expose] public section


/-! # A common moment majorant at every speed order -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Slightly Length
variable {d r s x U V : ℝ}

theorem shift_jet (h : 1 < d) (p : 0 < price (d-1) x) (n : ℕ) :
    iteratedDeriv (n+1) (shift d r s) x = (index r s:ℝ)*jet n (d-1) 0 x := by
  induction n generalizing x with
  | zero =>
    have c : Continuous (price (d-1)) := by unfold price; fun_prop
    rw [iteratedDeriv_one]
    exact (((log_deriv (show 0 < price (d-1) x+0 by simpa)).const_add (-log d)).const_mul
      (index r s:ℝ) |>.congr_of_eventuallyEq
        ((c.continuousAt.eventually (lt_mem_nhds p)).mono fun _ b => shift_eq h b)).deriv
  | succ n ih =>
    have c : Continuous (price (d-1)) := by unfold price; fun_prop
    rw [iteratedDeriv_succ]
    exact (((jet_deriv n (show 0 < price (d-1) x+0 by simpa)).const_mul
      (index r s:ℝ)).congr_of_eventuallyEq
        ((c.continuousAt.eventually (lt_mem_nhds p)).mono fun _ b => ih b)).deriv

def cost (n : ℕ) (d x : ℝ) :=
  (n.factorial:ℝ)*(d-1)^n / price (d-1) x^(n+1)

lemma jet_bounds (h : 1 < d) (p : 0 < price (d-1) x) (n : ℕ) {v : ℝ} (a : 0 ≤ v) :
    0 ≤ jet n (d-1) v x ∧ jet n (d-1) v x ≤ cost n d x*(d-1) := by
  have t := sub_pos.mpr h
  unfold jet slope cost
  refine ⟨by positivity,?_⟩
  rw [div_pow]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_left₀ p.le (le_add_of_nonneg_right a) (n+1)))
      (Nat.cast_nonneg _)).trans_eq ?_
  rw [pow_succ (d-1)]
  ring

theorem moments (h : 1 < d) (p : 0 < price (d-1) x) (i : 0 < r) (j : r < 1)
    (n k : ℕ) :
    Integrable (fun s => |iteratedDeriv (n+1) (shift d r s) x|^k) expo ∧
    (∫ s, |iteratedDeriv (n+1) (shift d r s) x|^k ∂expo) ≤
      (cost n d x*((d-1)/(1-r)))^k*k.factorial := by
  have t := sub_pos.mpr h
  have l := sub_pos.mpr j
  let C := cost n d x*((d-1)/(1-r))
  have c : 0 ≤ cost n d x := by unfold cost; positivity
  have b : ∀ᵐ s ∂expo, ‖|iteratedDeriv (n+1) (shift d r s) x|^k‖ ≤ C^k*s^k := by
    filter_upwards [expo_pos] with s m
    have z : (index r s:ℝ) ≤ s/(1-r) :=
      (Nat.floor_le (div_pos m (neg_pos.mpr (log_neg i j))).le).trans
        (div_le_div_of_nonneg_left m.le l (by linarith [log_le_sub_one_of_pos i]))
    obtain ⟨u,v⟩ := jet_bounds h p n (le_refl 0)
    rw [shift_jet h p,abs_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ((mul_le_mul z v u (by positivity)).trans_eq
      (by unfold C; ring)) _
  have a := (expo_pow k).1.const_mul (C^k)
  have f : Integrable (fun s => |iteratedDeriv (n+1) (shift d r s) x|^k) expo := by
    refine a.mono' ?_ b
    simp_rw [shift_jet h p]
    have u : Measurable (fun s => (index r s:ℝ)) := (measurable_of_countable (fun i : ℕ => (i:ℝ))).comp (mi r)
    exact ((continuous_abs.measurable.comp (u.mul_const _)).pow_const _).aestronglyMeasurable
  refine ⟨f,(integral_mono_ae f a (b.mono fun s e => (le_norm_self _).trans e)).trans_eq ?_⟩
  rw [integral_const_mul,(expo_pow k).2]

end SparseLaw.Slope.LogInsert.Inward
