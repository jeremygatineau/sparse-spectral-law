module

public import SparseLaw.Slope.PrimitiveBranch
public import SparseLaw.Slope.PowerAction

@[expose] public section


/-! # The bounded adjoint on the completed log laws

Reindex unit tests by the normalised signed operator. Its transpose
preserves the completion by the one-insertion identity on generators.
The resulting operator does not depend on the bound used to define it.
-/
open MeasureTheory Set Real
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Branch
open Weak
variable {Ω : Type} [MeasurableSpace Ω] (P : Branch Ω)

structure Acts (n : ℕ) where
  M : ℝ
  pos : 0 < M
  bound : ∀ f : UnitTest n, SmoothBound (n+1) (P.operator f.k).val M

variable {P} {n m : ℕ}

def Powers.acts {B : ℝ} (h : P.Powers (n+1) B) : P.Acts n where
  M := 1 + actionCost (n+1) B P.mass
  pos := add_pos_of_pos_of_nonneg one_pos (actionCost_nn _ h.pos P.mass_nn)
  bound := by
    intro f
    have b := h.leading le_rfl (j := 1) le_rfl f.unit
    rw [T_one,mul_one] at b
    exact b.mono (le_add_of_nonneg_left one_pos.le)

namespace Acts
variable (a : P.Acts n)

def normed (f : UnitTest n) := scale a.pos (a.bound f)

def raw : Samples n →L[ℝ] Samples n := a.M • reindex a.normed

lemma image (u : ℝ) : a.raw (sample n u) = (P.turn n u).val := by
  apply BoundedContinuousFunction.ext
  intro f
  change a.M * anti (a.normed f).k.val u = eval f (P.turn n u)
  rw [P.eval_turn]
  exact unscale a.pos (a.bound f) u

def adjoint : Law n →L[ℝ] Law n :=
  lift a.raw (fun u => by rw [a.image]; exact (P.turn n u).property)

lemma single (u : ℝ) : a.adjoint (point n u) = P.turn n u := Law.ext (a.image u)

lemma estimate (σ : Law n) : ‖a.adjoint σ‖ ≤ a.M * ‖σ‖ := by
  apply norm_le (mul_nonneg a.pos.le (norm_nonneg _))
  intro f
  change ‖a.M * eval (a.normed f) σ‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg a.pos.le]
  exact mul_le_mul_of_nonneg_left (eval_norm _ _) a.pos.le

theorem on_law {μ : Measure ℝ} (h : Integrable (fun u => u) μ) :
    a.adjoint (centre n μ) = ∫ u, P.turn n u ∂μ := by
  rw [centre,← a.adjoint.integral_comp_comm (point_int n h)]
  simp_rw [a.single]

theorem evaluate {μ : Measure ℝ} (h : Integrable (fun u => u) μ) (f : UnitTest n) :
    eval f (a.adjoint (centre n μ)) = ∫ u, anti (P.operator f.k).val u ∂μ := by
  rw [a.on_law h,← (eval f).integral_comp_comm (P.turn_int n h)]
  simp_rw [P.eval_turn]

theorem difference {μ ν : Measure ℝ} (h : Integrable (fun u => u) μ)
    (j : Integrable (fun u => u) ν) (f : UnitTest n) :
    eval f (a.adjoint (centre n μ-centre n ν)) =
      (∫ u, anti (P.operator f.k).val u ∂μ) - ∫ u, anti (P.operator f.k).val u ∂ν := by
  rw [map_sub,map_sub,a.evaluate h,a.evaluate j]

theorem coherent (b : P.Acts m) (p : n ≤ m) (σ : Law n) :
    weaken p (a.adjoint σ) = b.adjoint (weaken p σ) := by
  let D := reindex (Weak.restrict p)
  refine Law.ext (agree (D.comp a.raw) (b.raw.comp D) ?_ σ)
  intro u
  change D (a.raw (sample n u)) = b.raw (sample m u)
  rw [a.image,b.image]
  apply BoundedContinuousFunction.ext
  intro f
  exact (P.eval_turn (Weak.restrict p f) u).trans (P.eval_turn f u).symm

end Acts
end SparseLaw.Slope.LogInsert.Branch
