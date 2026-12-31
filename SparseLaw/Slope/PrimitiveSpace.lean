module

public import SparseLaw.Slope.SmoothTests
public import SparseLaw.Slope.LogAdjoint
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section


/-! # Completion of the centred log laws

Index the unit ball by the derivative k of the centred primitive Ik.
At index n the primitive has n+2 derivatives. The discrete topology
on the index set gives the ordinary sup norm over all tests.

The closed span of the point differences δᵤ−δ₀ is also the closed
span of all first-moment differences. Integrate the point differences
in that closed space, using their Lipschitz dependence on u.
-/
open MeasureTheory Set Real
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Weak

structure UnitTest (n : ℕ) where
  k : C1
  unit : SmoothBound (n+1) k.val 1

instance (n : ℕ) : TopologicalSpace (UnitTest n) := ⊥
instance (n : ℕ) : DiscreteTopology (UnitTest n) := ⟨rfl⟩

abbrev Samples (n : ℕ) := UnitTest n →ᵇ ℝ

variable {n m : ℕ}

lemma UnitTest.bound (f : UnitTest n) (x y : ℝ) :
    |anti f.k.val x - anti f.k.val y| ≤ |x-y| := by
  simpa using diff_bound (K := 1) (anti_deriv f.k.val) f.unit.val x y

lemma UnitTest.zero (f : UnitTest n) (x : ℝ) : |anti f.k.val x| ≤ |x| := by
  simpa using f.bound x 0

def sample (n : ℕ) (u : ℝ) : Samples n :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun f => anti f.k.val u,continuous_of_discreteTopology⟩ (|u|+|u|) fun f g =>
      (dist_le_norm_add_norm _ _).trans (add_le_add (f.zero u) (g.zero u))

def space (n : ℕ) : Submodule ℝ (Samples n) :=
  (Submodule.span ℝ (range (sample n))).topologicalClosure

lemma closed (n : ℕ) : IsClosed (space n : Set (Samples n)) :=
  Submodule.isClosed_topologicalClosure _

def Law (n : ℕ) := ↥(space n)

instance (n : ℕ) : NormedAddCommGroup (Law n) := inferInstanceAs (NormedAddCommGroup (space n))
instance (n : ℕ) : NormedSpace ℝ (Law n) := inferInstanceAs (NormedSpace ℝ (space n))
instance (n : ℕ) : CompleteSpace (Law n) := (closed n).completeSpace_coe

def Law.val (σ : Law n) : Samples n := (show ↥(space n) from σ).val
theorem Law.property (σ : Law n) : σ.val ∈ space n := (show ↥(space n) from σ).property
theorem Law.ext {σ τ : Law n} (h : σ.val = τ.val) : σ = τ := Subtype.ext h

def point (n : ℕ) (u : ℝ) : Law n :=
  show ↥(space n) from ⟨sample n u,Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self u))⟩

def eval (f : UnitTest n) : Law n →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ f).comp (space n).subtypeL

@[simp] lemma eval_point (f : UnitTest n) (u : ℝ) :
    eval f (point n u) = anti f.k.val u := rfl

theorem ext {u v : Law n} (h : ∀ f, eval f u = eval f v) : u = v :=
  Law.ext (BoundedContinuousFunction.ext h)

lemma eval_norm (f : UnitTest n) (u : Law n) : ‖eval f u‖ ≤ ‖u‖ :=
  u.val.norm_coe_le_norm _

lemma norm_le {u : Law n} {M : ℝ} (p : 0 ≤ M) (h : ∀ f, ‖eval f u‖ ≤ M) :
    ‖u‖ ≤ M := (BoundedContinuousFunction.norm_le p).mpr h

lemma point_dist (n : ℕ) (u v : ℝ) : ‖point n u-point n v‖ ≤ |u-v| := by
  apply norm_le (abs_nonneg _)
  intro f
  rw [map_sub]
  exact f.bound u v

lemma point_cont (n : ℕ) : Continuous (point n) := by
  apply LipschitzWith.continuous (K := 1)
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  simpa only [dist_eq_norm,Real.norm_eq_abs,NNReal.coe_one,one_mul] using point_dist n u v

lemma point_norm (n : ℕ) (u : ℝ) : ‖point n u‖ ≤ |u| :=
  norm_le (abs_nonneg _) fun f => f.zero u

variable {μ : Measure ℝ}

def centre (n : ℕ) (μ : Measure ℝ) : Law n := ∫ u, point n u ∂μ

theorem point_int (n : ℕ) (h : Integrable (fun x => x) μ) :
    Integrable (point n) μ :=
  h.abs.mono' (point_cont n).stronglyMeasurable.aestronglyMeasurable
    (.of_forall (point_norm n))

theorem centred (h : Integrable (fun x => x) μ) (f : UnitTest n) :
    eval f (centre n μ) = ∫ u, anti f.k.val u ∂μ :=
  ((eval f).integral_comp_comm (point_int n h)).symm

theorem differences {ν : Measure ℝ} (h : Integrable (fun x => x) μ)
    (j : Integrable (fun x => x) ν) (f : UnitTest n) :
    eval f (centre n μ-centre n ν) =
      (∫ u, anti f.k.val u ∂μ) - ∫ u, anti f.k.val u ∂ν := by
  rw [map_sub,centred h,centred j]

end SparseLaw.Slope.LogInsert.Weak
