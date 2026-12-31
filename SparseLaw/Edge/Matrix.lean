module

public import RadialCDF
public import WeakLimit
public import WindowLaw
public import SparseLaw.Edge.AllOrders
public import SparseLaw.Tree.CosteZhu
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # The edge of the law for the Bernoulli matrices

Coste and Zhu (the pinned `spectralEdgeCheck` library) show that every weak limit of the
empirical spectral measures has a radial distribution function that is, at its continuity points, the limit of
the regularized radial average on the Poisson tree. In normalized units this average is the one of the
stationary recursion (`regularized_eq`), so the limiting law is a `Stationary.Model` (`model`), and the
cubic balance and the coefficients of the expansion follow from their stationary forms.

The measure lives in the units of the adjacency matrix. The argument of F = `radial` is the squared radius
after division of the matrix by √d. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped NNReal
namespace SparseLaw.MatrixEdge
open SpectralEdge SpectralEdge.TreeSpace Stationary PoissonMoments

variable {d : ℝ≥0} {q η : ℝ} {μ : Measure ℂ}

/-- The regularized radial average on the tree in normalized units. -/
theorem regularized_eq (hd : 1 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) :
    1 - (∫ ω, (inputs d q η).R q ω ∂law d) =
      regular d (radius d q) (Real.sqrt d * η) := by
  have h := normalized_law hd hq he
  have hd0 := zero_lt_one.trans hd
  have sp : 0 < √(d:ℝ) := Real.sqrt_pos.mpr hd0
  have rr : radius d q ^ 2 = √(d:ℝ)^2*q := by
    rw [radius, Real.sq_sqrt (mul_pos hd0 hq).le, Real.sq_sqrt hd0.le]
  have m := h.copies.aemeasurable_fst.mul h.copies.aemeasurable_snd
  have i : Integrable ((inputs d q η).R q) (law d) := by
    refine .of_bound (m.div (aemeasurable_const.add m)).aestronglyMeasurable 1 ?_
    filter_upwards [h.positive he] with ω ⟨a, b⟩
    rw [Inputs.R, Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  rw [show 1 - ∫ ω, (inputs d q η).R q ω ∂law d = ∫ ω, (1 - (inputs d q η).R q ω) ∂law d by
    rw [integral_sub (integrable_const _) i]; simp]
  refine integral_congr_ae ((h.positive he).mono fun ω ⟨a, b⟩ => ?_)
  simp only [Inputs.R, Star.pair, rr]
  simp only [inputs] at a b ⊢
  generalize branchSum _ _ false ω = u at a ⊢
  generalize branchSum _ _ true ω = v at b ⊢
  have H : 0 < q + u/√(d:ℝ)*(v/√(d:ℝ)) := by positivity
  rw [one_sub_div H.ne', add_sub_cancel_right]
  field_simp

/-- The radial distribution function in normalized squared radius. -/
def radial (d : ℝ≥0) (μ : Measure ℂ) (q : ℝ) :=
  if q < 0 then 0 else Radial.cdf μ (radius d q)

/-- The distribution function as the mass of a sublevel set. -/
theorem radial_eq (hd : 0 < (d:ℝ)) (q : ℝ) :
    radial d μ q = μ.real {z : ℂ | ‖z‖ ^ 2 / d ≤ q} := by
  unfold radial
  split_ifs with h
  · rw [show {z : ℂ | ‖z‖ ^ 2 / d ≤ q} = ∅ from Set.eq_empty_of_forall_notMem fun z hz =>
      (h.trans_le (by positivity)).not_ge hz, measureReal_empty]
  · refine congrArg _ (Set.ext fun z => ?_)
    rw [Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq, radius,
      Real.le_sqrt (norm_nonneg z) (mul_nonneg hd.le (not_lt.mp h)), div_le_iff₀ hd, mul_comm]

variable [IsProbabilityMeasure μ]

/-- The limiting CDF in normalized squared radius. The regularizer
is removed only after passage to the deterministic spectral limit. -/
def model (hd : 1 < (d:ℝ)) (hw : ModelEdge.Weak d μ) : Model (law d) d where
  inputs := inputs d
  law _ _ hq he := normalized_law hd hq he
  F := radial d μ
  mono x y xy := by
    rw [radial_eq (zero_lt_one.trans hd), radial_eq (zero_lt_one.trans hd)]
    exact measureReal_mono fun _ h => le_trans h xy
  convergence q hq hc := by
    have hd0 := zero_lt_one.trans hd
    have hp : 0 < radius d q := Real.sqrt_pos.mpr (mul_pos hd0 hq)
    have e : radius d q ^ 2 / d = q := by
      rw [radius, Real.sq_sqrt (mul_pos hd0 hq).le, mul_div_cancel_left₀ _ hd0.ne']
    have R {r : ℝ} (hr : 0 ≤ r) : radial d μ (r^2/d) = Radial.cdf μ r := by
      rw [radial, ite_eq_right (by positivity : 0 ≤ r^2/(d:ℝ)).not_gt, radius, mul_div_cancel₀ _ hd0.ne',
        Real.sqrt_sq hr]
    have cont : ContinuousAt (Radial.cdf μ) (radius d q) := by
      have c : ContinuousAt (fun r => radial d μ (r^2/d)) (radius d q) :=
        ContinuousAt.comp (g := radial d μ) (by rwa [e]) (by fun_prop)
      exact c.congr ((lt_mem_nhds hp).mono fun r hr => R hr.le)
    have lim := Manuscript.radial_limit hd hw (Plant.small_log hd) _ hp cont
    rw [← R hp.le, e] at lim
    have scale : Tendsto (fun η : ℝ => √(d:ℝ) * η) (𝓝[>] 0) (𝓝[>] 0) :=
      ((continuous_const_mul √(d:ℝ)).tendsto' 0 0 (mul_zero _)).inf (tendsto_principal_principal.mpr fun η hη =>
        mul_pos (Real.sqrt_pos.mpr hd0) hη)
    exact (lim.comp scale).congr' (by
      filter_upwards [self_mem_nhdsWithin] with η hη using (regularized_eq hd hq hη).symm)

/-- Select a raw Bernoulli limit. Existence suffices because we prove the
expansion separately for every weak limit. -/
def spectralLaw (hd : 1 < (d:ℝ)) : Measure ℂ :=
  (ESD.exists_weak hd (Plant.small_log hd)).choose

instance spectralProbability (hd : 1 < (d:ℝ)) : IsProbabilityMeasure (spectralLaw hd) :=
  (ESD.exists_weak hd (Plant.small_log hd)).choose_spec.1

/-- The selected law is a weak limit in probability. -/
theorem spectralWeak (hd : 1 < (d:ℝ)) : ModelEdge.Weak d (spectralLaw hd) :=
  (ESD.exists_weak hd (Plant.small_log hd)).choose_spec.2

/-- The stationary model of the selected limit. -/
def bernoulliModel (hd : 1 < (d:ℝ)) : Model (law d) d :=
  model hd (spectralWeak hd)

/-- **Edge balance** for the Bernoulli matrices: the cubic balance, the mass next to the edge, and the window. -/
theorem edge_balance (hd : 1 < (d:ℝ)) :
    let P := bernoulliModel hd
    let c := 1 / (1 - 1 / (d:ℝ))
    let L := (𝓝 (1:ℝ)) ×ˢ (𝓝[>] (0:ℝ))
    ModelEdge.Weak d (spectralLaw hd) ∧
    (∀ q, 0 < q → ContinuousAt (radial d (spectralLaw hd)) q →
      Tendsto (P.regularized q) (𝓝[>] 0) (𝓝 (radial d (spectralLaw hd) q))) ∧
    Tendsto (fun z : ℝ × ℝ => (z.2 + (1 - z.1) * P.mean z.1 z.2) /
      (P.mean z.1 z.2)^3) L (𝓝 c) ∧
    Tendsto (fun z : ℝ × ℝ => (1 - P.regularized z.1 z.2) /
      (P.mean z.1 z.2)^2) L (𝓝 1) ∧
    Tendsto (fun h => (1 - radial d (spectralLaw hd) (1-h)) / h) (𝓝[>] 0) (𝓝 (1/c)) ∧
    ∀ u : ℝ, ∃ f : ℝ, (0 < f ∧ c * f^3 + u * f = 1) ∧
      (∀ g : ℝ, 0 < g ∧ c * g^3 + u * g = 1 → g = f) ∧
      Tendsto (fun ε => P.mean (1 + u * ε^2) (ε^3) / ε) (𝓝[>] 0) (𝓝 f) := by
  intro P c L
  exact ⟨spectralWeak hd, P.convergence, Stationary.cubic_balance P hd⟩

/-- Every version of the weak limit has the coefficients of the recursion in d alone. -/
theorem tailSeries_edgeCoefficient (hd : 1 < (d:ℝ)) (hw : ModelEdge.Weak d μ) :
    TailSeries (radial d μ) (edgeCoefficient d) :=
  Stationary.tailSeries_edgeCoefficient (model hd hw) hd

/-- **Edge expansion** for the Bernoulli matrices: one sequence for every truncation and every version of the weak limit. -/
theorem edge_series_unique (hd : 1 < (d:ℝ)) :
    ModelEdge.Weak d (spectralLaw hd) ∧
    (fun h => 1 - radial d (spectralLaw hd) (1-h) -
      (((d:ℝ)-1)/d*h + (d+2:ℝ)/(d*(d+1:ℝ))*h^2))
      =O[𝓝[>] (0:ℝ)] (fun h => h^3) ∧
    ∃! a : ℕ → ℝ, (∀ ν : Measure ℂ, IsProbabilityMeasure ν → ModelEdge.Weak d ν →
      TailSeries (radial d ν) a) ∧ a 0 = 0 ∧ a 1 = ((d:ℝ)-1)/d ∧
      a 2 = (d+2:ℝ)/(d*(d+1:ℝ)) := by
  exact ⟨spectralWeak hd, Stationary.edge_quadratic (bernoulliModel hd) hd, edgeCoefficient d,
    ⟨fun ν _ hw => tailSeries_edgeCoefficient hd hw, rfl, edgeCoefficient_one hd, edgeCoefficient_two hd⟩,
    fun b hb => (hb.1 _ inferInstance (spectralWeak hd)).unique (tailSeries_edgeCoefficient hd (spectralWeak hd))⟩

/-- A recursive specification independent of the order of truncation. -/
def coefficient (hd : 1 < (d:ℝ)) := tailCoefficient (radial d (spectralLaw hd))

/-- The right-limit coefficients are the values of the recursion. -/
theorem coefficient_eq (hd : 1 < (d:ℝ)) : coefficient hd = edgeCoefficient d :=
  tailCoefficient_eq (bernoulliModel hd) hd

/-- The expansion with the right-limit coefficients, and each coefficient as the limit of the residual. -/
theorem tailSeries_coefficient (hd : 1 < (d:ℝ)) :
    TailSeries (radial d (spectralLaw hd)) (coefficient hd) ∧
    ∀ n, Tendsto (tailResidual (radial d (spectralLaw hd)) n) (𝓝[>] 0)
      (𝓝 (coefficient hd n)) := by
  rw [coefficient_eq hd]
  have s := tailSeries_edgeCoefficient hd (spectralWeak hd)
  exact ⟨s, fun n => (s.residual n).1⟩

/-- The cubic coefficient of the Bernoulli edge expansion. -/
theorem coefficient_three (hd : 1 < (d:ℝ)) : coefficient hd 3 =
    -(5*(d:ℝ)^4 + 18*d^3 + 28*d^2 + 26*d + 13) / (d*(d-1)*(d+1)^2*(d^2+d+1)) := by
  rw [coefficient_eq]
  exact edgeCoefficient_three hd

end SparseLaw.MatrixEdge

namespace SparseLaw.AmplitudeEdge
open Set
variable {d : ℝ≥0}

/-- Regularity and density at the edge (`model_smooth`, `model_density`) for every weak spectral limit of the
Bernoulli matrix. -/
theorem spectral_density {ν : Measure ℂ} [IsProbabilityMeasure ν] (hd : 1 < (d:ℝ))
    (hw : SpectralEdge.ModelEdge.Weak d ν) :
    (∀ k : ℕ, ∃ ρ > 0, ContDiffOn ℝ k (MatrixEdge.radial d ν) (Icc (1-ρ) 1)) ∧
    ∃ ρ > 0, ∃ f : ℝ → ℝ, ContinuousOn f (Icc (1-ρ) 1) ∧ (∀ q ∈ Icc (1-ρ) 1, 0 < f q) ∧
      f 1 = 1 - 1/(d:ℝ) ∧
      (∀ q ∈ Icc (1-ρ) 1, HasDerivWithinAt (MatrixEdge.radial d ν) (f q) (Icc (1-ρ) 1) q) ∧
      ∀ a ∈ Icc (1-ρ) 1, ∀ b ∈ Icc (1-ρ) 1, a ≤ b →
        MatrixEdge.radial d ν b - MatrixEdge.radial d ν a = ∫ q in a..b, f q :=
  ⟨(model_smooth (MatrixEdge.model hd hw) hd).1, model_density (MatrixEdge.model hd hw) hd⟩

end SparseLaw.AmplitudeEdge
