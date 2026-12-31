module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section


/-! # Small facts about zero eigenvalues and cycles

* The survival probability: s = 1 - exp(-d s) has a positive solution for d > 1 (`exists_root`), and at d = 1 + ε it lies
  between 2ε(1-2ε) and 2ε (`root_bounds`). So s² = 4ε² + O(ε³), where s² bounds the fraction of nonzero eigenvalues.
* The mean over all vertex permutations of the overlap n Σ aᵢ b_σ(i) of two probability vectors is one
  (`shuffled_overlap`).
* A directed path has only zero eigenvalues and a directed cycle has only eigenvalues of modulus one (`path_charpoly`,
  `cycle_eigenvalue`). A long path and a long cycle look alike near a typical vertex. -/
open Finset Set
noncomputable section
namespace SparseLaw.Agenda

/-- For d > 1 the survival equation has a positive solution. -/
theorem exists_root {d : ℝ} (hd : 1 < d) : ∃ s, 0 < s ∧ s = 1 - Real.exp (-(d*s)) := by
  have d0 : 0 < d := one_pos.trans hd
  have a0 : 0 < (d-1)/d := div_pos (sub_pos.2 hd) d0
  have c : ContinuousOn (fun s => 1 - Real.exp (-(d*s)) - s) (Icc ((d-1)/d) 1) := by fun_prop
  have low : 0 ≤ 1 - Real.exp (-(d*((d-1)/d))) - (d-1)/d := by
    rw [mul_div_cancel₀ _ d0.ne', Real.exp_neg, show 1 - (Real.exp (d-1))⁻¹ - (d-1)/d = d⁻¹ - (Real.exp (d-1))⁻¹ by
      field_simp; ring, sub_nonneg]
    exact inv_anti₀ d0 (by linarith [Real.add_one_le_exp (d-1)])
  have high : 1 - Real.exp (-(d*1)) - 1 ≤ 0 := by linarith [Real.exp_pos (-(d*1))]
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc' ((div_le_one d0).2 (by linarith)) c ⟨high, low⟩
  exact ⟨s, a0.trans_le hs.1, by simp only at e; linarith⟩

/-- **Just above degree one** the survival probability is 2ε up to an error 4ε². -/
theorem root_bounds {ε s : ℝ} (s0 : 0 < s) (hs : s = 1 - Real.exp (-((1+ε)*s))) :
    2*ε*(1-2*ε) ≤ s ∧ s ≤ 2*ε := by
  have s1 : s < 1 := by linarith [Real.exp_pos (-((1+ε)*s))]
  have log : -Real.log (1-s) = (1+ε)*s := by
    rw [show 1-s = Real.exp (-((1+ε)*s)) by linarith, Real.log_exp, neg_neg]
  have S := Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, s1⟩)
  rw [log] at S
  have up : s ≤ 2*ε := by
    have h := sum_le_hasSum (Finset.range 2) (fun n _ => by positivity) S
    norm_num [Finset.sum_range_succ] at h
    by_contra! c
    nlinarith
  refine ⟨?_, up⟩
  have G : HasSum (fun n : ℕ => s^(n+1)/2 + if n = 0 then s/2 else 0) (s/(1-s)/2 + s/2) := by
    refine HasSum.add ?_ (hasSum_ite_eq 0 (s/2))
    have := ((hasSum_geometric_of_lt_one s0.le s1).mul_left (s/2))
    refine (by simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this : HasSum _ _).congr_fun fun n => ?_
    ring
  have h := hasSum_le (fun n => ?_) S G
  · have p : 0 < 1-s := sub_pos.2 s1
    have k : ε*(2*(1-s)) ≤ s := by
      have : ε*s ≤ s^2/(2*(1-s)) := by
        have e : s/(1-s)/2 + s/2 = s + s^2/(2*(1-s)) := by field_simp; ring
        linarith
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    nlinarith
  · rcases n with _ | n
    · simp
    · simp only [Nat.succ_ne_zero, ite_false, add_zero]
      gcongr
      push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

/-- **A shuffled pair has mean overlap one.** -/
theorem shuffled_overlap {V : Type*} [Fintype V] [DecidableEq V] {a b : V → ℝ} (ha : ∑ i, a i = 1) (hb : ∑ i, b i = 1) :
    (∑ σ : Equiv.Perm V, (Fintype.card V : ℝ) * ∑ i, a i * b (σ i))/(Fintype.card (Equiv.Perm V) : ℝ) = 1 := by
  -- the sum of b(σ i) over σ does not depend on i
  have same (i j : V) : ∑ σ : Equiv.Perm V, b (σ i) = ∑ σ : Equiv.Perm V, b (σ j) :=
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun σ => by simp
  have each (i : V) : (Fintype.card V : ℝ) * ∑ σ : Equiv.Perm V, b (σ i) = Fintype.card (Equiv.Perm V) := by
    have h : ∑ j, ∑ σ : Equiv.Perm V, b (σ j) = Fintype.card (Equiv.Perm V) := by
      rw [Finset.sum_comm]
      simp [Equiv.sum_comp, hb]
    rw [← h, Finset.sum_congr rfl fun j _ => same j i]
    simp
  have : ∑ σ : Equiv.Perm V, (Fintype.card V : ℝ) * ∑ i, a i * b (σ i) = Fintype.card (Equiv.Perm V) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc _ = ∑ i, a i * ((Fintype.card V : ℝ) * ∑ σ : Equiv.Perm V, b (σ i)) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring
      _ = _ := by simp only [each, ← Finset.sum_mul, ha, one_mul]
  rw [this, div_self (by positivity)]

/-- The directed path 0 → 1 → ... → n-1. -/
def path (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun i j => if (i:ℕ)+1 = j then 1 else 0

/-- The directed cycle of a permutation, in particular of `finRotate n`. -/
def cycle (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := (finRotate n).permMatrix ℂ

/-- All eigenvalues of a directed path are zero. -/
theorem path_charpoly (n : ℕ) : (path n).charpoly = Polynomial.X^n := by
  have tri : (path n).IsUpperTriangular := fun i j h => ite_eq_right (by have : (j:ℕ) < i := h; omega)
  rw [Matrix.charpoly_of_isUpperTriangular _ tri]
  simp [path]

/-- All eigenvalues of a directed cycle have modulus one. -/
theorem cycle_eigenvalue (n : ℕ) {z : ℂ} (hz : (cycle n).charpoly.IsRoot z) : ‖z‖ = 1 := by
  obtain ⟨v, v0, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2
    (by rwa [Polynomial.IsRoot, Matrix.eval_charpoly] at hz)
  rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.scalar_apply, cycle, Matrix.permMatrix_mulVec] at e
  have p (i : Fin n) : ‖z‖ * ‖v i‖ = ‖v (finRotate n i)‖ := by
    have := congrFun e i
    simp only [Matrix.mulVec_diagonal, Function.comp_apply] at this
    rw [← this, norm_mul]
  have s : ‖z‖ * ∑ i, ‖v i‖ = ∑ i, ‖v i‖ := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => p i, Equiv.sum_comp (finRotate n) fun i => ‖v i‖]
  have pos : 0 < ∑ i, ‖v i‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 v0
    exact Finset.sum_pos' (fun _ _ => norm_nonneg _) ⟨i, Finset.mem_univ i, norm_pos_iff.2 hi⟩
  exact mul_right_cancel₀ pos.ne' (s.trans (one_mul _).symm)

end SparseLaw.Agenda
