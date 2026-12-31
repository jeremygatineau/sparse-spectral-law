module

public import Mathlib.Topology.Algebra.Module.Cardinality
public import SparseLaw.Tree.Mixture
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! Stationary messages at the level of laws.

`Law μ d q η p` says that the random variables p on a probability space realize one step of the
recursion X = V/(q + U V), V = η + d⁻¹ Σ X over the children, whose incoming message has the law of
its own output. The space is arbitrary, and different parameters may use different spaces. A `Family`
collects such laws for all q, η > 0. It defines the mean m(q,η) = E X and the regularized radial
distribution function F_η(q) = 1 - E[UV/(q + UV)]. A `Model` also has the limit F of F_η as η → 0.

This file has the elementary consequences: positivity, X ≤ 1/η, all moments of X, the first three
moments of V, and E[UV] = (m + η)². `Edge/CubicBalance` proves the cubic balance for every model. The laws are realized
on the Poisson tree in `Tree/Realization`, and by the matrices in `Edge/Matrix`. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.Stationary
open PoissonMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The inputs U and V at the root and the messages of the children. -/
structure Inputs (Ω : Type*) where
  U : Ω → ℝ
  V : Ω → ℝ
  child : ℕ → Ω → ℝ

/-- The message X = V/(q + UV). -/
def Inputs.X (p : Inputs Ω) (q : ℝ) (i : Ω) := p.V i / (q + p.U i * p.V i)

/-- The radial observable UV/(q + UV) = U X. -/
def Inputs.R (p : Inputs Ω) (q : ℝ) (i : Ω) :=
  p.U i * p.V i / (q + p.U i * p.V i)

/-- One step whose incoming message is its own output X, which is
nonnegative. Positivity of the inputs and the bound X ≤ 1/η follow. -/
structure Law (μ : Measure Ω) (d : ℝ≥0) (q η : ℝ) (p : Inputs Ω) : Prop
    extends Step μ d η (p.X q) p.U p.V p.child where
  nonneg : ∀ᵐ i ∂μ, 0 ≤ p.X q i

section law
variable {d : ℝ≥0} {q η : ℝ} {p : Inputs Ω} (h : Law μ d q η p)
include h

lemma Law.positive (he : 0 < η) : ∀ᵐ i ∂μ, 0 < p.U i ∧ 0 < p.V i :=
  (h.toStep.ge h.nonneg).mono fun _ g => ⟨he.trans_le g.1, he.trans_le g.2⟩

lemma Law.bounded (hq : 0 < q) (he : 0 < η) : ∀ᵐ i ∂μ, p.X q i ≤ 1 / η := by
  filter_upwards [h.toStep.ge h.nonneg] with ω g
  have up := he.trans_le g.1
  have vp := he.trans_le g.2
  unfold Inputs.X
  rw [div_le_div_iff₀ (by positivity) he, one_mul, mul_comm]
  exact (mul_le_mul_of_nonneg_right g.1 vp.le).trans (le_add_of_nonneg_left hq.le)

variable [IsProbabilityMeasure μ]

/-- The message has moments of every order. -/
lemma Law.power (hq : 0 < q) (he : 0 < η) (k : ℕ) : Integrable (fun i => p.X q i ^ k) μ := by
  refine .of_bound ((h.children 0).pow (n := k)).aemeasurable_snd.aestronglyMeasurable
    ((1 / η)^k) ?_
  filter_upwards [h.nonneg, h.bounded hq he] with i hi hb
  rw [Real.norm_of_nonneg (pow_nonneg hi k)]
  exact pow_le_pow_left₀ hi hb k

lemma Law.moments (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) :
    let m := ∫ i, p.X q i ∂μ
    let b := ∫ i, p.X q i ^ 2 ∂μ
    let c := ∫ i, p.X q i ^ 3 ∂μ
    Raw μ p.V (m+η) ((m+η)^2+b/d) ((m+η)^3+3*(m+η)*b/d+c/(d:ℝ)^2) :=
  h.toStep.raw h.nonneg he hd
    ⟨⟨by simpa using h.power hq he 1, rfl⟩, ⟨h.power hq he 2, rfl⟩, ⟨h.power hq he 3, rfl⟩⟩

/-- The two inputs are independent with mean m + η. -/
lemma Law.product (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) :
    Mean μ (fun i => p.U i * p.V i) (((∫ i, p.X q i ∂μ) + η)^2) := by
  have v := (h.moments hd hq he).one
  rw [pow_two]
  exact (Mean.mk (h.copies.integrable_iff.mpr v.int) (h.copies.integral_eq.trans v.eq)).mul v
    h.independent

lemma Law.mean_pos (hq : 0 < q) (he : 0 < η) : 0 < ∫ i, p.X q i ∂μ := by
  refine (integral_nonneg_of_ae h.nonneg).lt_of_ne fun e => ?_
  have z := (integral_eq_zero_iff_of_nonneg_ae h.nonneg (by simpa using h.power hq he 1)).mp e.symm
  obtain ⟨i, zi, ui, vi⟩ := (z.and (h.positive he)).exists
  exact (div_pos vi (by positivity) : 0 < p.X q i).ne' zi

/-- q m ≤ m + η, since q X ≤ V. -/
lemma Law.mean_le (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) :
    q * (∫ i, p.X q i ∂μ) ≤ (∫ i, p.X q i ∂μ) + η := by
  refine ((Mean.mk (by simpa using h.power hq he 1) rfl).scale q).le (h.moments hd hq he).one ?_
  filter_upwards [h.positive he] with i ⟨u, v⟩
  rw [Inputs.X, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [mul_pos (mul_pos u v) v]

/-- 0 ≤ 1 - F_η(q) ≤ (m + η)²/q. -/
lemma Law.radial (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) :
    (∫ i, p.R q i ∂μ) ∈ Set.Icc 0 (((∫ i, p.X q i ∂μ) + η)^2 / q) := by
  have b : ∀ᵐ i ∂μ, 0 ≤ p.R q i ∧ p.R q i ≤ p.U i * p.V i / q := by
    filter_upwards [h.positive he] with i ⟨u, v⟩
    unfold Inputs.R
    exact ⟨by positivity, by gcongr; exact le_add_of_nonneg_right (by positivity)⟩
  have P := h.product hd hq he
  refine ⟨integral_nonneg_of_ae (b.mono fun _ => And.left), ?_⟩
  rw [← P.eq, ← integral_div]
  exact integral_mono_of_nonneg (b.mono fun _ => And.left) (P.int.div_const q)
    (b.mono fun _ => And.right)

end law

variable [IsProbabilityMeasure μ] {d : ℝ≥0}

/-- Stationary laws at every positive parameter pair. Values at
nonpositive parameters are unused. -/
structure Family (μ : Measure Ω) (d : ℝ≥0) where
  inputs : ℝ → ℝ → Inputs Ω
  law : ∀ q η, 0 < q → 0 < η → Law μ d q η (inputs q η)

/-- The mean message m(q,η). -/
def Family.mean (P : Family μ d) (q η : ℝ) := ∫ i, (P.inputs q η).X q i ∂μ

/-- The regularized radial distribution function F_η(q). -/
def Family.regularized (P : Family μ d) (q η : ℝ) :=
  1 - ∫ i, (P.inputs q η).R q i ∂μ

/-- The regularized CDF is defined by the radial identity. F is its limit
at continuity points. Only the tail slope and the edge expansion use F. -/
structure Model (μ : Measure Ω) (d : ℝ≥0) extends Family μ d where
  F : ℝ → ℝ
  mono : Monotone F
  convergence : ∀ q, 0 < q → ContinuousAt F q →
    Tendsto (fun η => 1 - ∫ i, (inputs q η).R q i ∂μ) (𝓝[>] 0) (𝓝 (F q))

end SparseLaw.Stationary
