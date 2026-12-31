module

public import SparseLaw.Slope.BranchControl
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public section


/-! # Bounded smooth tests on the log line

The bound is common to the value and all derivatives through the stated
order. Taking one derivative loses exactly one order. The composition
estimate only bounds derivatives of the inner argument, not its value.
-/
open MeasureTheory Set Filter Topology Real
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert

structure SmoothBound (n : ℕ) (f : ℝ → ℝ) (M : ℝ) : Prop where
  smooth : ContDiff ℝ n f
  bound : ∀ i ≤ n, ∀ u, |iteratedDeriv i f u| ≤ M

namespace SmoothBound
variable {n : ℕ} {f g : ℝ → ℝ} {M N : ℝ}

lemma val (h : SmoothBound n f M) (u : ℝ) : |f u| ≤ M := by simpa using h.bound 0 (by omega) u
lemma nn (h : SmoothBound n f M) : 0 ≤ M := (abs_nonneg _).trans (h.val 0)
lemma mono (h : SmoothBound n f M) (m : M ≤ N) : SmoothBound n f N :=
  ⟨h.smooth,fun _ i _ => (h.bound _ i _).trans m⟩
lemma lower (h : SmoothBound (n+1) f M) : SmoothBound n f M :=
  ⟨h.smooth.of_le (by exact_mod_cast Nat.le_succ n),fun i j => h.bound i (by omega)⟩

lemma zero (c : Continuous f) (v : ∀ u, |f u| ≤ M) : SmoothBound 0 f M := by
  refine ⟨by simpa using (contDiff_zero.mpr c : ContDiff ℝ 0 f),?_⟩
  intro i j u
  obtain rfl := Nat.eq_zero_of_le_zero j
  simpa using v u

lemma step (v : ∀ u, |f u| ≤ M) (d : ∀ u, HasDerivAt f (g u) u)
    (h : SmoothBound n g M) : SmoothBound (n+1) f M := by
  have e : deriv f = g := funext fun u => (d u).deriv
  constructor
  · rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_deriv,e]
    exact ⟨fun u => (d u).differentiableAt,by simp,h.smooth⟩
  intro i j u
  cases i with
  | zero => simpa using v u
  | succ i => rw [iteratedDeriv_succ',e]; exact h.bound i (by omega) u

lemma diff (h : SmoothBound (n+1) f M) (u : ℝ) : HasDerivAt f (deriv f u) u :=
  (h.smooth.differentiable (by simp)).differentiableAt.hasDerivAt

lemma prime (h : SmoothBound (n+1) f M) : SmoothBound n (deriv f) M := by
  have c := h.smooth
  rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_deriv] at c
  refine ⟨c.2.2,fun i j u => ?_⟩
  rw [← iteratedDeriv_succ']
  exact h.bound _ (by omega) _

lemma add (h : SmoothBound n f M) (k : SmoothBound n g N) :
    SmoothBound n (fun u => f u + g u) (M+N) := by
  induction n generalizing f g with
  | zero => exact zero (h.smooth.continuous.add k.smooth.continuous) fun u =>
      (abs_add_le _ _).trans (add_le_add (h.val u) (k.val u))
  | succ n ih => exact step (fun u => (abs_add_le _ _).trans
      (add_le_add (h.val u) (k.val u))) (fun u => (h.diff u).add (k.diff u)) (ih h.prime k.prime)

lemma scale (h : SmoothBound n f M) (c : ℝ) :
    SmoothBound n (fun u => c*f u) (|c| * M) := by
  induction n generalizing f with
  | zero =>
    exact zero (continuous_const.mul h.smooth.continuous) fun u => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.val _) (abs_nonneg _)
  | succ n ih =>
    exact step (fun u => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.val _) (abs_nonneg _))
      (fun u => (h.diff u).const_mul c) (ih h.prime)

lemma mul (h : SmoothBound n f M) (k : SmoothBound n g N) :
    SmoothBound n (fun u => f u*g u) (2^n*M*N) := by
  induction n generalizing f g with
  | zero =>
    refine zero (h.smooth.continuous.mul k.smooth.continuous) fun u => ?_
    rw [abs_mul,pow_zero,one_mul]
    exact mul_le_mul (h.val _) (k.val _) (abs_nonneg _) h.nn
  | succ n ih =>
    refine step (fun u => ?_) (fun u => (h.diff u).mul (k.diff u)) ?_
    · rw [abs_mul]
      exact (mul_le_mul (h.val _) (k.val _) (abs_nonneg _) h.nn).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h.nn (one_le_pow₀ (by norm_num))) k.nn)
    · exact ((ih h.prime k.lower).add (ih h.lower k.prime)).mono (by rw [pow_succ]; exact le_of_eq (by ring))

def compCost (K : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => 1+2^n * compCost K n * K

lemma comp_nonneg (p : 0 ≤ N) (j : ℕ) : 0 ≤ compCost N j := by
  induction j with
  | zero => simp [compCost]
  | succ n ih => rw [compCost]; positivity

lemma compose {a : ℝ → ℝ} (h : SmoothBound n f M)
    (d : ∀ u, HasDerivAt g (a u) u) (k : SmoothBound n a N) :
    SmoothBound n (fun u => f (g u)) (compCost N n*M) := by
  induction n generalizing f with
  | zero =>
    rw [compCost,one_mul]
    exact zero (h.smooth.continuous.comp (continuous_iff_continuousAt.mpr
      fun u => (d u).continuousAt)) fun _ => h.val _
  | succ n ih =>
    have z := h.nn
    have i := k.nn
    have s := comp_nonneg i n
    refine step (fun u => (h.val _).trans ?_) (fun u => (h.diff _).comp u (d u)) ?_
    · rw [compCost]; exact le_mul_of_one_le_left z (le_add_of_nonneg_right (by positivity))
    exact ((ih h.prime k.lower).mul k.lower).mono (by rw [compCost]; linarith)

end SmoothBound
end SparseLaw.Slope.LogInsert
