module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # Small nonzero eigenvalues of an integer matrix

An integer matrix has few small nonzero eigenvalues: at most Σ|M i j| / |log r| of them satisfy 0 < |λ| ≤ r < 1
(`small_roots`).

The lowest nonzero coefficient of the characteristic polynomial is an integer, and up to sign it is the product of the
nonzero eigenvalues. So Σ log|λ| ≥ 0 over the nonzero eigenvalues. On the other side Σ log⁺|λ| is the Mahler measure of
the characteristic polynomial, the mean of log|det(z-M)| on the unit circle. A determinant is at most the product of the
ℓ¹ norms of its rows, and 1 + x ≤ exp x, so this mean is at most Σ|M i j|. -/
open Finset Polynomial Matrix Real
namespace SparseLaw.Agenda

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A determinant is at most the product of the ℓ¹ norms of the rows. -/
lemma norm_det_le (M : Matrix V V ℂ) : ‖M.det‖ ≤ ∏ i, ∑ j, ‖M i j‖ := by
  rw [← det_transpose, det_apply, prod_univ_sum]
  refine (norm_sum_le _ _).trans ?_
  have e (σ : Equiv.Perm V) : ‖Equiv.Perm.sign σ • ∏ i, Mᵀ (σ i) i‖ = ∏ i, ‖M i (σ i)‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, norm_prod]
  simp only [e]
  rw [← sum_image (f := fun p : V → V => ∏ i, ‖M i (p i)‖) (g := fun σ : Equiv.Perm V => (σ : V → V))
    fun _ _ _ _ h => DFunLike.coe_injective h]
  exact sum_le_sum_of_subset_of_nonneg (fun p _ => by simp) fun _ _ _ => prod_nonneg fun _ _ => norm_nonneg _

/-- The sum of log⁺|λ| over the eigenvalues is at most the sum of the entries in absolute value. -/
lemma log_mahler_le (M : Matrix V V ℂ) : M.charpoly.logMahlerMeasure ≤ ∑ i, ∑ j, ‖M i j‖ := by
  rw [logMahlerMeasure_def]
  refine circleAverage_mono_on_of_le_circle ?_ fun z hz => ?_
  · exact (analyticOnNhd_id.aeval_polynomial M.charpoly).meromorphicOn.circleIntegrable_log_norm
  have z1 : ‖z‖ = 1 := by simpa using hz
  have S : 0 ≤ ∑ i, ∑ j, ‖M i j‖ := by positivity
  rcases eq_or_ne (eval z M.charpoly) 0 with h | h
  · simpa [h] using S
  rw [log_le_iff_le_exp (norm_pos_iff.2 h), eval_charpoly, exp_sum]
  refine (norm_det_le _).trans (prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_)
  refine le_trans ?_ (add_one_le_exp _)
  calc ∑ j, ‖(scalar V z - M) i j‖ ≤ ∑ j, ((if i = j then 1 else 0) + ‖M i j‖) := by
        refine sum_le_sum fun j _ => (norm_sub_le _ _).trans (add_le_add_left ?_ _)
        by_cases ij : i = j <;> simp [scalar_apply, ij, z1]
    _ = _ := by rw [sum_add_distrib, sum_ite_eq]; simp [add_comm]

/-- The nonzero eigenvalues of an integer matrix have a product of modulus at least one. -/
lemma one_le_prod (M : Matrix V V ℤ) :
    1 ≤ (((M.map (Int.castRingHom ℂ)).charpoly.roots.filter (· ≠ 0)).map fun a => ‖a‖).prod := by
  set p := (M.map (Int.castRingHom ℂ)).charpoly
  have p0 : p ≠ 0 := (charpoly_monic _).ne_zero
  let q := ((p.roots.filter (· ≠ 0)).map fun a => X - C a).prod
  have split : p = X^(p.roots.count 0)*q := by
    have e := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (charpoly_monic (M.map (Int.castRingHom ℂ)))
      (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
    change (p.roots.map fun a => X - C a).prod = p at e
    conv_lhs => rw [← e, ← Multiset.filter_add_not (· = 0) p.roots, Multiset.map_add, Multiset.prod_add]
    rw [Multiset.filter_eq', Multiset.map_replicate, Multiset.prod_replicate, map_zero, sub_zero]
  have q0 : q.coeff 0 = p.coeff (p.roots.count 0) := by
    generalize p.roots.count 0 = m at split
    simpa [split] using (coeff_X_pow_mul q m 0).symm
  have norm : ‖q.coeff 0‖ = ((p.roots.filter (· ≠ 0)).map fun a => ‖a‖).prod := by
    rw [coeff_zero_eq_eval_zero, eval_multiset_prod, Multiset.map_map, ← normHom_apply, map_multiset_prod,
      Multiset.map_map]
    simp
  have ne : ‖q.coeff 0‖ ≠ 0 := by
    rw [norm]
    exact Multiset.prod_ne_zero (by simp)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, p.coeff (p.roots.count 0) = k := ⟨M.charpoly.coeff _, by
    rw [show p = M.charpoly.map (Int.castRingHom ℂ) from charpoly_map M _, coeff_map]; rfl⟩
  rw [← norm]
  rw [q0, hk, Complex.norm_intCast] at ne ⊢
  exact_mod_cast Int.one_le_abs (by simpa using ne)

/-- **Few small nonzero eigenvalues.** -/
theorem small_roots (M : Matrix V V ℤ) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) :
    |log r| * ((M.map (Int.castRingHom ℂ)).charpoly.roots.filter fun a => a ≠ 0 ∧ ‖a‖ ≤ r).card ≤
      ∑ i, ∑ j, |(M i j : ℝ)| := by
  have upper := log_mahler_le (M.map (Int.castRingHom ℂ))
  have lower := one_le_prod M
  set R := (M.map (Int.castRingHom ℂ)).charpoly.roots with hR
  rw [logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots, (charpoly_monic _).leadingCoeff, norm_one, log_one,
    zero_add, ← hR] at upper
  have L : 0 ≤ ((R.filter (· ≠ 0)).map fun a => log ‖a‖).sum := by
    have e : ((R.filter (· ≠ 0)).map fun a => log ‖a‖).sum = log ((R.filter (· ≠ 0)).map fun a => ‖a‖).prod := by
      rw [log_multiset_prod, Multiset.map_map]
      · rfl
      · simp only [Multiset.mem_map, Multiset.mem_filter]
        rintro x ⟨a, ⟨-, ha⟩, rfl⟩
        exact norm_ne_zero_iff.2 ha
    rw [e]; exact log_nonneg lower
  have lr : log r < 0 := log_neg r0 r1
  have key (T : Multiset ℂ) : ((T.filter (· ≠ 0)).map fun a => log ‖a‖).sum +
      |log r| * (T.filter fun a => a ≠ 0 ∧ ‖a‖ ≤ r).card ≤ (T.map fun a => log⁺ ‖a‖).sum := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a T ih =>
      have pl : log ‖a‖ ≤ log⁺ ‖a‖ := le_max_right _ _
      have pn : 0 ≤ log⁺ ‖a‖ := posLog_nonneg
      by_cases a0 : a = 0
      · simpa [a0] using ih
      by_cases ar : ‖a‖ ≤ r
      · have := log_le_log (norm_pos_iff.2 a0) ar
        simp only [Multiset.filter_cons_of_pos (p := (· ≠ 0)) T a0,
          Multiset.filter_cons_of_pos (p := fun a => a ≠ 0 ∧ ‖a‖ ≤ r) T ⟨a0, ar⟩, Multiset.map_cons, Multiset.sum_cons,
          Multiset.card_cons, Nat.cast_succ, abs_of_neg lr] at ih ⊢
        linarith
      · simp only [Multiset.filter_cons_of_pos (p := (· ≠ 0)) T a0,
          Multiset.filter_cons_of_neg (p := fun a => a ≠ 0 ∧ ‖a‖ ≤ r) T fun h => ar h.2, Multiset.map_cons,
          Multiset.sum_cons] at ih ⊢
        linarith
  have := key R
  simp only [map_apply, eq_intCast, Complex.norm_intCast] at upper
  linarith

end SparseLaw.Agenda
