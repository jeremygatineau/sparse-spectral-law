module

public import SparseLaw.Tools.RectSlopes
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section


/-! # Recover derivatives in one variable from ordered divided differences

One spare order gives Lipschitz continuity after the last derivative.
The ambient interval may include either endpoint. -/
open Set
noncomputable section
namespace SparseLaw.RectSlopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A B : Set ℝ} {C : ℝ} {f : ℝ → E} {k : ℕ}

theorem smooth_curve (u : UniqueDiffOn ℝ A) (b : (0:ℝ) ∈ B) (c : 0 ≤ C)
    (h : RectSlopes C (k+1) A B (fun x _ => f x)) :
    ContDiffOn ℝ k f A ∧ ∀ j ≤ k, ∀ x ∈ A,
      ‖iteratedDerivWithin j f A x‖ ≤ ((k+1).factorial : ℝ)*C := by
  induction k generalizing f C with
  | zero =>
    refine ⟨by simpa using (h.lip b).continuousOn,?_⟩
    intro j hj x hx
    simpa [Nat.eq_zero_of_le_zero hj] using h.bound x hx 0 b
  | succ k ih =>
    have d (x) (hx : x ∈ A) : HasDerivWithinAt f (derivWithin f A x) A x :=
      h.partial_x u hx b
    have r := h.deriv (g := fun x _ => derivWithin f A x) c u (fun x hx _ _ => d x hx)
    obtain ⟨a,t⟩ := ih (by positivity) r
    constructor
    · rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin u]
      exact ⟨fun x hx => (d x hx).differentiableWithinAt,by simp,a⟩
    intro j hj x hx
    cases j with
    | zero =>
      rw [iteratedDerivWithin_zero]
      exact (h.bound x hx 0 b).trans (le_mul_of_one_le_left c
        (by exact_mod_cast Nat.factorial_pos (k+2)))
    | succ j =>
      rw [iteratedDerivWithin_succ']
      exact (t j (by omega) x hx).trans_eq (by rw [Nat.factorial_succ (k+1)]; push_cast; ring)

end SparseLaw.RectSlopes
