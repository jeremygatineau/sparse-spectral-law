module

public import Mathlib.Probability.ConditionalProbability
public import SparseLaw.Slightly.Atom
public import SparseLaw.Slightly.Expansion

@[expose] public section


/-! # The profile conditional on a nonzero point

The numerator and denominator both have order ε². Their ratio gives the
strict distribution function of the rescaled deficit in normalized squared
radius. The expansion at zero and the limit at infinity give both endpoints. -/

open MeasureTheory Filter Topology Set
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly
open SpectralEdge MatrixEdge

variable {μ : ℝ≥0 → Measure ℂ} [∀ d, IsProbabilityMeasure (μ d)]

/-- At every positive threshold the conditional distribution function tends to G/2. -/
theorem conditional_profile (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ => (1 - radial (1+ε).toNNReal (μ (1+ε).toNNReal) (1 - ε*x)) /
      (1 - (μ (1+ε).toNNReal).real {0})) (𝓝[>] 0) (𝓝 (G x/2)) := by
  refine ((profile_at hμ hx).div (nonzero_mass hμ) (by norm_num)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (e : 0 < ε)
  exact mul_div_mul_left _ _ (by positivity : (ε^2)⁻¹ ≠ 0)

/-- The conditioning event has positive probability for small positive ε. -/
theorem conditional_mass_pos (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < 1 - (μ (1+ε).toNNReal).real {0} := by
  filter_upwards [(nonzero_mass hμ).eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 2))] with ε h
  exact pos_of_mul_pos_right h (by positivity : 0 ≤ (ε^2)⁻¹)

/-- The limiting distribution function has no mass at zero or infinity. -/
theorem conditional_endpoints :
    Tendsto (fun x => G x/2) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun x => G x/2) atTop (𝓝 1) := by
  have t : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have e := G_expansion.trans_tendsto (by simpa using t.pow 3)
  have g : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have a := e.add (t.add ((t.pow 2).const_mul (3/2 : ℝ)))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at a
    exact a.congr fun x => sub_add_cancel _ _
  exact ⟨by simpa using g.div_const 2, by simpa using G_infinity.div_const 2⟩

/-- In raw matrix units the normalized squared radius is ‖z‖²/d. -/
lemma conditional_ratio {d : ℝ≥0} (hd : 0 < (d:ℝ)) {ν : Measure ℂ} [IsProbabilityMeasure ν]
    {ε x : ℝ} (he : 0 < ε) (hx : 0 ≤ 1-ε*x) :
    (ProbabilityTheory.cond ν ({0}ᶜ : Set ℂ)).real {z : ℂ | (1-‖z‖^2/d)/ε < x} =
      (1-radial d ν (1-ε*x))/(1-ν.real {0}) := by
  let S := {z : ℂ | ‖z‖^2/(d:ℝ) ≤ 1-ε*x}
  have ms : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have eq : ({0}ᶜ : Set ℂ) ∩ {z : ℂ | (1-‖z‖^2/d)/ε < x} = Sᶜ := by
    ext z
    simp only [S, mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_ofPred_eq,
      not_le, div_lt_iff₀ he]
    constructor
    · rintro ⟨_,h⟩; linarith
    · intro h
      refine ⟨?_,by linarith⟩
      rintro rfl
      simp at h
      linarith
  rw [radial_eq hd, ← probReal_compl_eq_one_sub ms,
    ← probReal_compl_eq_one_sub (measurableSet_singleton (0:ℂ))]
  simp only [Measure.real, ProbabilityTheory.cond_apply (measurableSet_singleton (0:ℂ)).compl,
    eq, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [div_eq_inv_mul]

/-- Conditional on a nonzero point, the rescaled deficit has limiting strict CDF G/2. -/
theorem conditional_cdf (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ => let d := (1+ε).toNNReal
      (ProbabilityTheory.cond (μ d) ({0}ᶜ : Set ℂ)).real {z : ℂ | (1-‖z‖^2/d)/ε < x})
      (𝓝[>] 0) (𝓝 (G x/2)) := by
  refine (conditional_profile hμ hx).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1/x by positivity)] with ε h
  have ep := h.1
  have dp : 0 < ((1+ε).toNNReal : ℝ) := by rw [Real.coe_toNNReal _ (by positivity)]; positivity
  exact (conditional_ratio dp ep (sub_nonneg.2 ((le_div_iff₀ hx).1 h.2))).symm

end SparseLaw.Slightly
