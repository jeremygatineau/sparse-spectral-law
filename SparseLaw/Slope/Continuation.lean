module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section


/-! # Continuation of the log-response inverse

The last step has the same form for an ordinary
or a bordered system. Start with an onto operator A. A common lower
bound along A - γL allows equal Neumann steps all the way to γ = 1.
The two Banach spaces need not be the same.
-/
open Set
open scoped NNReal
namespace SparseLaw.Slope
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma perturb (A B : X →L[ℝ] Y) {C : ℝ} (hc : 0 < C)
    (onto : Function.Surjective A) (lower : ∀ x, ‖x‖ ≤ C*‖A x‖)
    (small : C*‖B‖ < 1) : Function.Surjective (A-B) := by
  choose R hR using onto
  intro y
  let T := fun x => R (y+B x)
  have contract : ContractingWith ⟨C*‖B‖, by positivity⟩ T := by
    refine ⟨small, LipschitzWith.of_dist_le_mul fun x x' => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    apply (lower _).trans
    rw [map_sub, show A (T x) = y+B x from hR _, show A (T x') = y+B x' from hR _,
      add_sub_add_left_eq_sub, ← map_sub]
    change _ ≤ C*‖B‖ * ‖x-x'‖
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (B.le_opNorm _) hc.le
  let x := contract.fixedPoint T
  have hx : T x = x := contract.fixedPoint_isFixedPt
  refine ⟨x, ?_⟩
  rw [sub_apply, ← hx, show A (T x) = y+B x from hR _, hx, add_sub_cancel_right]

/-- A uniform lower bound upgrades surjectivity at zero to a uniformly
bounded unique inverse on the whole segment. -/
theorem continuation (A L : X →L[ℝ] Y) {C : ℝ} (hc : 0 < C)
    (onto : Function.Surjective A)
    (lower : ∀ r ∈ Icc (0:ℝ) 1, ∀ x, ‖x‖ ≤ C*‖(A-r • L) x‖) :
    ∀ γ ∈ Icc (0:ℝ) 1, ∀ y, ∃! x, (A-γ • L) x = y ∧ ‖x‖ ≤ C*‖y‖ := by
  intro γ hγ y
  obtain ⟨n, hn⟩ := exists_nat_gt (C*‖L‖)
  have n0 : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  let δ := γ/n
  have δ0 := div_nonneg hγ.1 n0.le
  have last : (n:ℝ)*δ = γ := mul_div_cancel₀ _ n0.ne'
  have small : C*‖δ • L‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg δ0, show C*(δ*‖L‖) = γ*(C*‖L‖)/(n:ℝ) by unfold δ; ring,
      div_lt_one n0]
    exact (mul_le_of_le_one_left (by positivity) hγ.2).trans_lt hn
  have step : ∀ k : ℕ, k ≤ n → Function.Surjective (A-((k:ℝ)*δ) • L) := by
    intro k hk
    induction k with
    | zero => simpa using onto
    | succ k ih =>
      have hkn : k ≤ n := by omega
      have mem : (k:ℝ)*δ ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg (Nat.cast_nonneg _) δ0,
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn) δ0).trans (last.trans_le hγ.2)⟩
      rw [Nat.cast_succ, add_mul, one_mul, add_smul, ← sub_sub]
      exact perturb _ _ hc (ih hkn) (lower _ mem) small
  have H := step n le_rfl
  rw [last] at H
  obtain ⟨x,hx⟩ := H y
  refine ⟨x, ⟨hx, hx ▸ lower γ hγ x⟩, fun z hz => ?_⟩
  have h := lower γ hγ (z-x)
  simpa [map_sub, hz.1, hx, sub_eq_zero] using h

end SparseLaw.Slope
