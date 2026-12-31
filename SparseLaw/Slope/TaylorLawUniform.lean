module

public import SparseLaw.Slope.TaylorLawEstimate

@[expose] public section


/-! # Quantitative Taylor consequences of the mixed equations -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Nodes
open Weak

variable {I : Set ℝ} {P : ℝ → LogProb} {C D : ℕ → ℝ} {r : ℕ}

lemma segment (c : Convex ℝ I) {x h : ℝ} (p : x ∈ I) (q : x+h ∈ I) :
    ∀ t ∈ Icc (0:ℝ) 1, x+h*t ∈ I := by
  intro t l
  have e := c p q (sub_nonneg.mpr l.2) l.1 (sub_add_cancel 1 t)
  rw [smul_eq_mul,smul_eq_mul,show (1-t)*x+t*(x+h) = x+h*t by ring] at e
  exact e

def scalarCost (C D : ℕ → ℝ) (r : ℕ) (B : ℝ) :=
  max B (cost B (lawCost C D (r+1)) (r+1))

lemma scalarCost_nn (C D : ℕ → ℝ) (r : ℕ) {B : ℝ} (p : 0 ≤ B) :
    0 ≤ scalarCost C D r B := p.trans (le_max_left _ _)

structure Data (I : Set ℝ) (r : ℕ) (C D : ℕ → ℝ) (B : ℝ) (f : ℝ → ℝ) where
  law : ℝ → LogProb
  reads : Read
  equation : ∀ i < r+1, Nonempty (Equation I law (2*i) (C i) (D i))
  mixed : Mixed reads (2*(r+1)) I B
  size : ∀ x ∈ I, |reads 0 x (law x) []| ≤ B
  value : ∀ x ∈ I, f x = reads 0 x (law x) []

namespace Data
variable {B : ℝ} {f : ℝ → ℝ} (A : Data I r C D B f) (b : ∀ i, 0 ≤ C i)
  (d : ∀ i, 0 ≤ D i) (p : 0 ≤ B) (c : Convex ℝ I)
include A b d p c

lemma scalar_bound : Bounded (scalarCost C D r B) (r+1) I f := by
  have v := stationary b d c A.equation
  intro xs x l w
  rw [dd_congr w A.value,Real.norm_eq_abs]
  by_cases e : xs = []
  · subst xs
    exact (A.size x w).trans (le_max_left _ _)
  exact (observable A.mixed c p (lawCost_nn _ _ _) v le_rfl xs x l w e).trans (le_max_right _ _)

theorem derivatives (o : IsOpen I) :
    ContDiffOn ℝ r f I ∧ ∀ x ∈ I, |iteratedDeriv r f x| ≤ derivativeCost r*scalarCost C D r B :=
  (A.scalar_bound b d p c).smooth (scalarCost_nn _ _ _ p) o

theorem expansion (o : IsOpen I) {x h : ℝ} (u : x ∈ I) (v : x+h ∈ I) :
    |f (x+h) - polynomial r f x h| ≤ derivativeCost r*scalarCost C D r B * |h|^(r+1) :=
  remainder ((A.scalar_bound b d p c).rect (scalarCost_nn _ _ _ p))
    (scalarCost_nn _ _ _ p) o x h (segment c u v)

end Data

lemma mark_weaken {n m : ℕ} (p : n ≤ m) (Q : LogProb) : weaken p (markLaw n Q) = markLaw m Q :=
  weaken_centre p Q.moment

end SparseLaw.Slope.LogInsert.Nodes
