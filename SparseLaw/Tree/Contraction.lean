module

public import SparseLaw.Tree.Mixture

@[expose] public section


/-! Contraction of the normalized Poisson sum on centred variables, in L².

If Y has the law of d⁻¹ Σ_{i<n} Dᵢ with n ~ Poisson(d) and pairwise independent centred copies Dᵢ of
X, then E Y² = E X² / d (`Smoothing.contraction`). In the applications Dᵢ is the *difference* of two
coupled children, so the dependence within each pair is unrestricted. -/
open MeasureTheory ProbabilityTheory Filter Topology SparseLaw.PoissonMoments
open scoped NNReal

namespace SparseLaw.Branching

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Smoothing a centered error at a fixed number of children. -/
theorem fixed_count {D : ℕ → Ω → ℝ} {v : ℝ}
    (hL : ∀ i, MemLp (D i) 2 μ) (hz : ∀ i, ∫ ω, D i ω ∂μ = 0)
    (hv : ∀ i, ∫ ω, D i ω ^ 2 ∂μ = v)
    (hi : Pairwise fun i j => IndepFun (D i) (D j) μ) (n : ℕ) (d : ℝ) :
    (∫ ω, ((∑ i ∈ Finset.range n, D i ω) / d) ^ 2 ∂μ) = n * v / d ^ 2 := by
  let s := Finset.range n
  have hsum := memLp_finsetSum' s (f := D) (fun i _ => hL i)
  have hzero : (∫ ω, (∑ i ∈ s, D i) ω ∂μ) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum s (fun i _ => (hL i).integrable one_le_two)]
    simp [hz]
  have h := IndepFun.variance_sum (X := D) (s := s) (fun i _ => hL i)
    (fun _ _ _ _ hij => hi hij)
  rw [variance_of_integral_eq_zero hsum.aestronglyMeasurable.aemeasurable hzero] at h
  have hvar (i : ℕ) : variance (D i) μ = v :=
    (variance_of_integral_eq_zero (hL i).aestronglyMeasurable.aemeasurable (hz i)).trans (hv i)
  simp only [div_pow, integral_div]
  congr 1
  simpa [Finset.sum_apply, hvar, s] using h

/-- Average over the offspring distribution. Only its first moment enters. -/
theorem random_count {D : ℕ → Ω → ℝ} {v d : ℝ} {p : ℕ → ℝ}
    (hd : 1 < d) (hp : HasSum (fun n => p n * n) d)
    (hL : ∀ i, MemLp (D i) 2 μ) (hz : ∀ i, ∫ ω, D i ω ∂μ = 0)
    (hv : ∀ i, ∫ ω, D i ω ^ 2 ∂μ = v)
    (hi : Pairwise fun i j => IndepFun (D i) (D j) μ) :
    HasSum (fun n => p n * ∫ ω, ((∑ i ∈ Finset.range n, D i ω) / d) ^ 2 ∂μ)
      (v / d) := by
  have h := hp.mul_right (v / d ^ 2)
  have hd0 : d ≠ 0 := by linarith
  rw [show d * (v / d ^ 2) = v / d by field_simp] at h
  simp_rw [fixed_count hL hz hv hi]
  simpa only [mul_div_assoc, mul_assoc] using h

/-- The output has the law of the normalized sum of independent copies.
Pairwise independence suffices for the second-moment calculation. -/
def Smoothing (μ : Measure Ω) (d : ℝ≥0) (X Y : Ω → ℝ) : Prop :=
  ∃ D : ℕ → Ω → ℝ, (∀ j, IdentDistrib (D j) X μ μ) ∧
    (Pairwise fun i j => IndepFun (D i) (D j) μ) ∧ Mixture μ d 0 Y D

/-- Smoothing divides the second moment of a centred variable by d. -/
theorem Smoothing.contraction {d : ℝ≥0} {X Y : Ω → ℝ}
    (h : Smoothing μ d X Y) (hd : 1 < (d:ℝ))
    (hx : MemLp X 2 μ) (hz : (∫ i, X i ∂μ) = 0) (hy : MemLp Y 2 μ) :
    (∫ i, Y i ^ 2 ∂μ) = (∫ i, X i ^ 2 ∂μ) / (d:ℝ) := by
  obtain ⟨D, copies, hi, mix⟩ := h
  have H := random_count hd (hasSum_count d) (fun j => (copies j).memLp_iff.mpr hx)
    (fun j => (copies j).integral_eq.trans hz)
    (fun j => ((copies j).pow (n := 2)).integral_eq) hi
  have K := mix.hasSum_integral hy.aestronglyMeasurable.aemeasurable
    (fun i => (copies i).aemeasurable_fst) (f := fun x => x^2) (by fun_prop) hy.integrable_sq
  simp only [input, zero_add] at K
  exact K.unique H

end SparseLaw.Branching
