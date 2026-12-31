module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure

@[expose] public section

/-!
# The definitions of `SparseLawChallenge.LimitingLaw`, repeated for the proofs

They are word for word those of the statement file and have the same imports. With the whole library
imported Lean can choose other instances, and the two copies would then differ in form.
-/

noncomputable section
namespace SparseLaw.LimitingLaw
open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics
open scoped NNReal ENNReal ContDiff BoundedContinuousFunction

/-! ### The random graph and its eigenvalues -/

/-- Directed graphs on `n` vertices, loops allowed: `A (i, j)` is true if there is an edge `i → j`,
and false otherwise. -/
abbrev Graph (n : ℕ) := Fin n × Fin n → Bool

/-- The edge probability `d/n`. For `1 ≤ n < d` it is replaced by one. -/
def edgeProb (d : ℝ≥0) (n : ℕ) : ℝ≥0 := min (d / n) 1

/-- The law of the random graph: all `n²` possible edges are independent with probability `d/n`. -/
def graphLaw (d : ℝ≥0) (n : ℕ) : Measure (Graph n) :=
  Measure.pi fun _ =>
    (edgeProb d n : ℝ≥0∞) • Measure.dirac true + (1 - edgeProb d n : ℝ≥0∞) • Measure.dirac false

/-- The adjacency matrix, with entries zero and one. -/
def adjacency {n : ℕ} (A : Graph n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if A (i, j) then 1 else 0

/-- The eigenvalues of the adjacency matrix: the `n` roots of its characteristic polynomial, with
multiplicity. -/
def eigenvalues {n : ℕ} (A : Graph n) : Multiset ℂ := (adjacency A).charpoly.roots

/-- The mean of `f(λ/√d)` over the `n` eigenvalues `λ` of the graph. -/
def spectralMean (d : ℝ≥0) {n : ℕ} (A : Graph n) (f : ℂ → ℝ) : ℝ :=
  ((eigenvalues A).map fun z => f (z / (√(d : ℝ) : ℝ))).sum / n

/-- `μ` is the limiting eigenvalue law of `A/√d`: for every bounded continuous function the mean over
the eigenvalues converges in probability to the integral with respect to `μ`. -/
def IsLimitLaw (d : ℝ≥0) (μ : ProbabilityMeasure ℂ) : Prop :=
  ∀ f : ℂ →ᵇ ℝ, ∀ ε > 0,
    Tendsto (fun n => (graphLaw d n).real {A | ε < |spectralMean d A f - ∫ z, f z ∂(μ : Measure ℂ)|})
      atTop (𝓝 0)

/-! ### The law at a fixed mean degree -/

/-- The mass of the closed disk `|z|² ≤ q`. -/
def radial (μ : ProbabilityMeasure ℂ) (q : ℝ) : ℝ := (μ : Measure ℂ).real {z | ‖z‖ ^ 2 ≤ q}

/-- The law of `(X₁ + … + X_N)/d`, where `N` is a Poisson variable of mean `d` and the `X_i` are
independent with law `ν`, and independent of `N`. -/
def poissonSum (d : ℝ≥0) (ν : ProbabilityMeasure ℝ) : Measure ℝ :=
  ((poissonMeasure d).prod (Measure.infinitePi fun _ : ℕ => (ν : Measure ℝ))).map
    fun w => (∑ i ∈ Finset.range w.1, w.2 i) / d

/-- `ν` is the law of a nonnegative solution of `X = V/(q + U V)` in law, not identically zero. Here
`U` and `V` are independent, both with the law of `(X₁ + … + X_N)/d` for independent copies `X_i` of `X`. -/
structure IsMessageLaw (d : ℝ≥0) (q : ℝ) (ν : ProbabilityMeasure ℝ) : Prop where
  nonneg : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x
  nontrivial : (ν : Measure ℝ) ≠ Measure.dirac 0
  equation : ((poissonSum d ν).prod (poissonSum d ν)).map (fun w => w.2 / (q + w.1 * w.2)) = ν

/-! ### Zero eigenvalues and cycles -/

/-- A set `S` of vertices is covered by disjoint directed cycles inside `S`, loops included: some
permutation maps `S` to itself and moves every vertex of `S` along an edge. -/
def IsCovered {n : ℕ} (A : Graph n) (S : Finset (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i ∈ S, σ i ∈ S ∧ A (i, σ i)

open Classical in
/-- The largest number of vertices that disjoint directed cycles cover. -/
def cyclePacking {n : ℕ} (A : Graph n) : ℕ := (Finset.univ.filter (IsCovered A)).sup Finset.card

/-- There is a directed path from `i` to `j`, possibly of length zero. -/
def Reaches {n : ℕ} (A : Graph n) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen fun i j => A (i, j)

/-- The vertices `i` and `j` are in the same strong component: there are paths in both directions. -/
def SameComponent {n : ℕ} (A : Graph n) (i j : Fin n) : Prop := Reaches A i j ∧ Reaches A j i

open Classical in
/-- The number of vertices of the strong component of `i`. -/
def componentSize {n : ℕ} (A : Graph n) (i : Fin n) : ℕ :=
  (Finset.univ.filter (SameComponent A i)).card

/-- The number of vertices of the largest strong component. -/
def largestComponent {n : ℕ} (A : Graph n) : ℕ := Finset.univ.sup (componentSize A)

/-! ### The limit of mean degree one -/

/-- `ν` is the law of a positive solution of `X = exp((x - 1) S/3) Y` in law. Here `S` is exponential
of mean one and independent of `Y`. For independent copies `X₁, X₂` of `X`, the law of `Y` is that of
`X₁ + X₂` with probability `1/3` and that of `1/(1/X₁ + X₂) = X₁/(1 + X₁ X₂)` with probability `2/3`. -/
structure IsCriticalLaw (x : ℝ) (ν : ProbabilityMeasure ℝ) : Prop where
  pos : ∀ᵐ y ∂(ν : Measure ℝ), 0 < y
  equation : ((expMeasure 1).prod
      ((1 / 3 : ℝ≥0∞) • ((ν : Measure ℝ).prod ν).map (fun w => w.1 + w.2) +
        (2 / 3 : ℝ≥0∞) • ((ν : Measure ℝ).prod ν).map (fun w => w.1 / (1 + w.1 * w.2)))).map
      (fun w => Real.exp ((x - 1) * w.1 / 3) * w.2) = ν

/-- The mass of the ring `1 - (d - 1) x < |z|² ≤ 1` under `μ`, divided by `(d - 1)²`. -/
def ringMass (d : ℝ) (μ : ProbabilityMeasure ℂ) (x : ℝ) : ℝ :=
  (1 - radial μ (1 - (d - 1) * x)) / (d - 1) ^ 2

end SparseLaw.LimitingLaw
