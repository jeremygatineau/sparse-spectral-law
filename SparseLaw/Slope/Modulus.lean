module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section


/-! # A Hölder modulus for a bounded family of responses

A step contracts the action error and can increase the argument error.
A small fractional power of the latter absorbs this increase. The family
need not be the graph of a function or be closed. -/

noncomputable section
namespace SparseLaw.Slope
open Filter Topology Real

private lemma small_exponent {ρ L : ℝ} (hρ : ρ < 1) (hl : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1/2 ∧ ρ*L^α < 1 := by
  have h : Tendsto (fun a : ℝ => ρ*L^a) (𝓝[>] 0) (𝓝 ρ) := by
    simpa using ((Real.continuous_const_rpow hl.ne').continuousWithinAt
      (x := 0) (s := Set.Ioi (0:ℝ))).tendsto.const_mul ρ
  exact (eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
      (h.eventually (gt_mem_nhds hρ)))).exists

/-- A relation form lets the next pair depend on the current tests. -/
theorem geometric_modulus {ρ L A C : ℝ} (hp : 0 < ρ) (hu : ρ < 1)
    (hl : 0 < L) (ha : 0 < A) (hc : 0 < C) :
    ∃ α M : ℝ, 0 < α ∧ α ≤ 1/2 ∧ 0 < M ∧ ∀ R : ℝ → ℝ → Prop,
      (∀ x y, R x y → 0 < x ∧ y ≤ A ∧
        ∃ x' y', R x' y' ∧ x' ≤ L*x ∧ y ≤ C*√x + ρ*y') →
      ∀ x y, R x y → y ≤ M*x^α := by
  obtain ⟨α,pα,uα,small⟩ := small_exponent hu hl
  let M := max A (C/(1-ρ*L^α))
  have pm : 0 < M := ha.trans_le (le_max_left _ _)
  have room : C + ρ*M*L^α ≤ M := by
    have h := (div_le_iff₀ (sub_pos.mpr small)).mp (show C/(1-ρ*L^α) ≤ M from le_max_right _ _)
    linarith only [h]
  refine ⟨α,M,pα,uα,pm,?_⟩
  intro R h
  have iter (n : ℕ) : ∀ x y, R x y → y ≤ M*x^α + ρ^n*A := by
    induction n with
    | zero =>
      intro x y r
      obtain ⟨px,b,_⟩ := h x y r
      simpa using b.trans (le_add_of_nonneg_left (by positivity : 0 ≤ M*x^α))
    | succ n ih =>
      intro x y r
      obtain ⟨px,b,x',y',g,le,step⟩ := h x y r
      rcases le_total 1 x with h1|h1
      · exact (b.trans ((le_max_left A _).trans (le_mul_of_one_le_right pm.le
          (one_le_rpow h1 pα.le)))).trans (le_add_of_nonneg_right (by positivity))
      have s : √x ≤ x^α := by
        rw [sqrt_eq_rpow]
        exact rpow_le_rpow_of_exponent_ge px h1 uα
      have k := Real.rpow_le_rpow (h _ _ g).1.le le pα.le
      rw [Real.mul_rpow hl.le px.le] at k
      calc
        y ≤ C*√x + ρ*y' := step
        _ ≤ C*x^α + ρ*(M*(L^α*x^α) + ρ^n*A) :=
          add_le_add (mul_le_mul_of_nonneg_left s hc.le) (mul_le_mul_of_nonneg_left
            ((ih _ _ g).trans (add_le_add_left (mul_le_mul_of_nonneg_left k pm.le) _)) hp.le)
        _ = (C+ρ*M*L^α)*x^α + ρ^(n+1)*A := by rw [pow_succ]; ring
        _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right room (by positivity)) _
  intro x y r
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hu).mul_const A
  have res := ge_of_tendsto (lim.const_add (M*x^α)) (.of_forall (fun n => iter n x y r))
  simpa using res

end SparseLaw.Slope
