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
# The limiting eigenvalue law of sparse random digraphs

The limiting eigenvalue law of directed Erdős–Rényi graphs of fixed mean degree `d > 1` has a positive
density outside the origin, which is smooth up to the unit circle. For every `d > 1` the limiting
fraction of nonzero eigenvalues is strictly smaller than the limiting fraction of vertices in the giant
strong component.

The adjacency matrix `A` belongs to a random directed graph on `n` vertices: its `n²` entries, loops
included, are independent and equal to one with probability `d/n`. As `n → ∞`, the empirical law of the
eigenvalues of `A/√d` converges to a deterministic law `μ_d` on the unit disk.

* `limit_law_exists`: the limit exists and is unique. **Known**: Sah, Sahasrabudhe, Sawhney,
  arXiv:2310.17635v2, Theorem 1.1, and in Lean Coste, Zhu, PALOMAR-2026-12-18-000135. It is included
  because the other theorems are about this law.
* `density`: `μ_d` is a point mass at the origin and a smooth positive density on the punctured disk. The
  density is smooth up to the unit circle, where it equals `(1 - 1/d)/π`.
* `edge_expansion`: the first three terms of the mass near the circle.
* `radial_equation`: for `0 < q < 1` the mass of the disk `|z|² ≤ q` is given by the only nontrivial
  solution of a distributional equation.
* `nonzero_mass`: the fraction of nonzero eigenvalues converges to `1 - μ_d({0})`, and so does the
  largest fraction of vertices that disjoint directed cycles can cover.
* `giant_component`: the limiting fraction of vertices in the largest strong component. **Known**: Karp,
  doi:10.1002/rsa.3240010106, and Bloznelis, Götze, Jaworski, arXiv:0911.3013v1, Theorem 1. It is
  included for the comparison with the eigenvalues.
* `zero_mass_lower`: a lower bound for `μ_d({0})`, the limiting fraction of zero eigenvalues. Together
  with `giant_component` it implies that the limiting fraction of nonzero eigenvalues is strictly
  smaller than that of the vertices in the giant strong component.
* `critical_law_exists`, `critical_profile`, `nonzero_mass_critical`: the limit `d → 1`. The mass near
  the circle, rescaled, converges with all derivatives to a profile `G`, which is given by an equation
  in law and increases from zero to two. The limiting fraction of nonzero eigenvalues is asymptotic to
  `2 (d - 1)²`.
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

/-- **Known theorem.** Existence: Sah, Sahasrabudhe, Sawhney, arXiv:2310.17635v2, Theorem 1.1. Lean proof of
existence and uniqueness: Coste, Zhu, `SpectralEdge.Challenge.unique_limit`, PALOMAR-2026-12-18-000135.
The limiting law exists and is unique. -/
theorem limit_law_exists {d : ℝ≥0} (hd : 1 < d) : ∃! μ, IsLimitLaw d μ := by
  sorry

/-! ### The law at a fixed mean degree -/

/-- The mass of the closed disk `|z|² ≤ q`. -/
def radial (μ : ProbabilityMeasure ℂ) (q : ℝ) : ℝ := (μ : Measure ℂ).real {z | ‖z‖ ^ 2 ≤ q}

/-- **Density.** The law is a point mass at the origin plus a density `f(|z|²)/π` on `0 < |z| < 1`. The
function `f` is positive and smooth on `(0,1]`, with one-sided derivatives at `1`, and
`f(1) = 1 - 1/d`. In particular no circle around the origin has positive mass, and the density has a
positive lower bound at any fixed distance from the origin. Two consequences are known, both by Coste,
Zhu, PALOMAR-2026-12-18-000135: `μ` is invariant under rotations (`rotational_invariance`, also
arXiv:2609.18369v1, Lemma 3), and its support is the closed unit disk (`theorem_one`). -/
theorem density {d : ℝ≥0} (hd : 1 < d) {μ : ProbabilityMeasure ℂ} (hμ : IsLimitLaw d μ) :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Ioc 0 1) ∧ (∀ q ∈ Ioc (0 : ℝ) 1, 0 < f q) ∧ f 1 = 1 - 1 / d ∧
      (μ : Measure ℂ) = (μ : Measure ℂ) {0} • Measure.dirac 0 +
        (volume.restrict {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}).withDensity
          fun z => ENNReal.ofReal (f (‖z‖ ^ 2) / Real.pi) := by
  sorry

/-- **Expansion at the circle.** The mass of the ring `1 - h < |z|² ≤ 1` as `h ↓ 0`. -/
theorem edge_expansion {d : ℝ≥0} (hd : 1 < d) {μ : ProbabilityMeasure ℂ} (hμ : IsLimitLaw d μ) :
    (fun h : ℝ => 1 - radial μ (1 - h) - (((d : ℝ) - 1) / d * h + ((d : ℝ) + 2) / (d * (d + 1)) * h ^ 2 -
        (5 * (d : ℝ) ^ 4 + 18 * d ^ 3 + 28 * d ^ 2 + 26 * d + 13) /
          (d * (d - 1) * (d + 1) ^ 2 * (d ^ 2 + d + 1)) * h ^ 3))
      =O[𝓝[>] 0] fun h => h ^ 4 := by
  sorry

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

/-- **The equation for the radial law.** For `0 < q < 1` the equation has exactly one nontrivial
solution, and the mass of the disk `|z|² ≤ q` is the mean of `q/(q + U V)`. With a regularization
`η > 0` added to `U` and `V`, the equation and the formula are known: Coste, Zhu, arXiv:2609.18369v1,
Proposition 5 and Lemma 6. -/
theorem radial_equation {d : ℝ≥0} (hd : 1 < d) {μ : ProbabilityMeasure ℂ} (hμ : IsLimitLaw d μ)
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    ∃ ν, (∀ ν', IsMessageLaw d q ν' ↔ ν' = ν) ∧
      radial μ q = ∫ w, q / (q + w.1 * w.2) ∂(poissonSum d ν).prod (poissonSum d ν) := by
  sorry

/-! ### Zero eigenvalues and cycles -/

/-- A set `S` of vertices is covered by disjoint directed cycles inside `S`, loops included: some
permutation maps `S` to itself and moves every vertex of `S` along an edge. -/
def IsCovered {n : ℕ} (A : Graph n) (S : Finset (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i ∈ S, σ i ∈ S ∧ A (i, σ i)

open Classical in
/-- The largest number of vertices that disjoint directed cycles cover. -/
def cyclePacking {n : ℕ} (A : Graph n) : ℕ := (Finset.univ.filter (IsCovered A)).sup Finset.card

/-- **Zero eigenvalues and cycles.** The fraction of nonzero eigenvalues and the largest fraction of
vertices covered by disjoint directed cycles both converge in probability to `1 - μ_d({0})`. -/
theorem nonzero_mass {d : ℝ≥0} (hd : 1 < d) {μ : ProbabilityMeasure ℂ} (hμ : IsLimitLaw d μ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (graphLaw d n).real
      {A | ε < |((eigenvalues A).countP (· ≠ 0) : ℝ) / n - (1 - (μ : Measure ℂ).real {0})|})
        atTop (𝓝 0) ∧
    Tendsto (fun n => (graphLaw d n).real
      {A | ε < |(cyclePacking A : ℝ) / n - (1 - (μ : Measure ℂ).real {0})|}) atTop (𝓝 0) := by
  sorry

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

/-- **Known theorem.** Karp, Random Struct. Algorithms 1 (1990) 73-93, doi:10.1002/rsa.3240010106. Both parts
are Theorem 1 of Bloznelis, Götze, Jaworski, arXiv:0911.3013v1, for one type of vertices.
The giant strong component. Let `s` be the positive solution of `s = 1 - exp(-d s)`. The fraction
of vertices in the largest strong component converges in probability to `s²`. With probability tending
to one no two different strong components have more than `ε n` vertices each, so there is only one
component with a positive fraction of the vertices. -/
theorem giant_component {d : ℝ≥0} (hd : 1 < d) {s : ℝ} (hs : 0 < s)
    (root : s = 1 - Real.exp (-(d * s))) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (graphLaw d n).real {A | ε < |(largestComponent A : ℝ) / n - s ^ 2|})
      atTop (𝓝 0) ∧
    Tendsto (fun n => (graphLaw d n).real {A | ∃ i j, ¬ SameComponent A i j ∧
      ε * n < componentSize A i ∧ ε * n < componentSize A j}) atTop (𝓝 0) := by
  sorry

/-- **A lower bound for the fraction of zero eigenvalues.** For `d > 1` the equation `s = 1 - exp(-d s)`
has exactly one positive solution `s`. The limiting fraction `μ_d({0})` of zero eigenvalues exceeds
`1 - s²` by at least `(d²/2) exp(-3d) s³`. By `giant_component` the number `s²` is the limiting fraction
of vertices in the giant strong component. So the limiting fraction of nonzero eigenvalues is strictly
smaller than that of these vertices. The weaker bound `exp(-d)` for `μ_d({0})` is known: Coste, Zhu,
arXiv:2609.18369v1, (1.6), in Lean `SpectralEdge.Challenge.zero_atom`, PALOMAR-2026-12-18-000135. -/
theorem zero_mass_lower {d : ℝ≥0} (hd : 1 < d) {μ : ProbabilityMeasure ℂ} (hμ : IsLimitLaw d μ)
    {s : ℝ} (hs : 0 < s) (root : s = 1 - Real.exp (-(d * s))) :
    1 - s ^ 2 + (d : ℝ) ^ 2 / 2 * Real.exp (-3 * d) * s ^ 3 ≤ (μ : Measure ℂ).real {0} := by
  sorry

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

/-- **The critical equation has exactly one solution** for every `x > 0`. -/
theorem critical_law_exists {x : ℝ} (hx : 0 < x) : ∃! ν, IsCriticalLaw x ν := by
  sorry

/-- The mass of the ring `1 - (d - 1) x < |z|² ≤ 1` under `μ`, divided by `(d - 1)²`. -/
def ringMass (d : ℝ) (μ : ProbabilityMeasure ℂ) (x : ℝ) : ℝ :=
  (1 - radial μ (1 - (d - 1) * x)) / (d - 1) ^ 2

/-- **The critical profile.** Let `μ d` be the limiting law for each `d > 1`. As `d ↓ 1` the rescaled
mass near the circle converges to a function `G` on `[0,∞)`, together with all derivatives and
uniformly on compact sets. For `x > 0` it is `G(x) = 4 E[X₁X₂/(1 + X₁X₂)]`, where `X₁, X₂` are
independent solutions of the critical equation. It is smooth, with one-sided derivatives at zero,
increases strictly from zero to two, and `G(x) = x + 3x²/2 - 15x³/2 + O(x⁴)` as `x ↓ 0`. -/
theorem critical_profile {μ : ℝ≥0 → ProbabilityMeasure ℂ} (hμ : ∀ d, 1 < d → IsLimitLaw d (μ d)) :
    ∃ G : ℝ → ℝ,
      (∀ x > 0, ∀ ν, IsCriticalLaw x ν →
        G x = 4 * ∫ w, w.1 * w.2 / (1 + w.1 * w.2) ∂(ν : Measure ℝ).prod ν) ∧
      (∀ (j : ℕ) (K : Set ℝ), IsCompact K → K ⊆ Ici 0 →
        TendstoUniformlyOn (fun (d : ℝ≥0) => iteratedDerivWithin j (ringMass d (μ d)) (Ici 0))
          (iteratedDerivWithin j G (Ici 0)) (𝓝[>] 1) K) ∧
      ContDiffOn ℝ ∞ G (Ici 0) ∧ StrictMonoOn G (Ici 0) ∧ G 0 = 0 ∧ Tendsto G atTop (𝓝 2) ∧
      (fun x => G x - (x + 3 / 2 * x ^ 2 - 15 / 2 * x ^ 3)) =O[𝓝[>] 0] fun x => x ^ 4 := by
  sorry

/-- **The limiting fraction of nonzero eigenvalues near degree one** is asymptotic to `2 (d - 1)²`.
Together with `critical_profile` this shows that nearly all nonzero eigenvalues of `A/√d` lie at
distance of order `d - 1` from the circle. -/
theorem nonzero_mass_critical {μ : ℝ≥0 → ProbabilityMeasure ℂ}
    (hμ : ∀ d, 1 < d → IsLimitLaw d (μ d)) :
    Tendsto (fun d : ℝ≥0 => (1 - (μ d : Measure ℂ).real {0}) / ((d : ℝ) - 1) ^ 2) (𝓝[>] 1) (𝓝 2) := by
  sorry

end SparseLaw.LimitingLaw
