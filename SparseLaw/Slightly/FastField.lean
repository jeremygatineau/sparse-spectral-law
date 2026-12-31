module

public import SparseLaw.Slightly.Profile

@[expose] public section


/-! # The simultaneous limit at positive field

For the one-message tests the only width restriction needed is η = o(ε²).
For the radial observable we also verify an explicit power. Each
subsequence has a further limit, identified by the interpolation argument
and uniqueness on the cubic tree.
-/
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace SparseLaw.Slightly
open Stationary Stationary.Tree

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)}
  {p : ∀ k, Inputs (Ω k)} {d : ℕ → ℝ≥0} {q ε η y : ℕ → ℝ} {x : ℝ}

theorem Approach.one_message (A : Approach μ p d q ε η x) (hx : 0 < x)
    {f : ℝ → ℝ} {l : ℝ} (hf : Test f l) :
    Tendsto (fun k => (ε k)⁻¹ * ∫ i, f ((p k).X (q k) i) ∂μ k)
      atTop (𝓝 (2 * ∫ z, lift f l z ∂fix (x-1))) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have A' := A.comp hns
  obtain ⟨φ,hφ,ρ,r₁,r₂,r₃,r₄⟩ := A'.exists_limit hx
  have L : Limit _ _ _ ρ := ⟨r₁,r₂,r₃,r₄⟩
  obtain ⟨ν,F,e⟩ := Limit.fixed (A'.comp hφ.tendsto_atTop) hx L
  have T := r₄ f l hf
  rw [e, integral_smul_measure, ENNReal.toReal_ofReal two_pos.le, smul_eq_mul, ← F.eq_fix] at T
  exact ⟨φ,T⟩

/-- The fast field for arbitrary stationary input realizations and all
admissible positive width sequences, with the inclusive threshold on K. -/
theorem fast_field [∀ k, IsProbabilityMeasure (μ k)]
    (hLaw : ∀ k, Law (μ k) (d k) (1-ε k*y k) (η k) (p k))
    (e0 : ∀ k, 0 < ε k) (el : Tendsto ε atTop (𝓝 0))
    (hd : ∀ k, (d k:ℝ) = 1 + ε k) (hy : Tendsto y atTop (𝓝 x)) (hx : 0 < x)
    (hη : ∀ k, 0 < η k) {K : ℝ} (hK : 40*(4*x+1) ≤ K)
    (tiny : ∀ᶠ k in atTop, η k ≤ ε k^K) :
    (∀ f l, Test f l → Tendsto (fun k => (ε k)⁻¹ * ∫ i, f ((p k).X (1-ε k*y k) i) ∂μ k)
      atTop (𝓝 (2 * ∫ z, lift f l z ∂fix (x-1)))) ∧
    Tendsto (fun k => ((ε k)^2)⁻¹ * ∫ i, (p k).R (1-ε k*y k) i ∂μ k) atTop (𝓝 (G x)) := by
  have small (a : ℝ) (ha : a ≤ K) : ∀ᶠ k in atTop, η k ≤ ε k^a := by
    filter_upwards [tiny, el.eventually (gt_mem_nhds one_pos)] with k hk h
    exact hk.trans (Real.rpow_le_rpow_of_exponent_ge (e0 k) h.le ha)
  have A : Approach μ p d (fun k => 1-ε k*y k) ε η x := by
    refine ⟨inferInstance,hLaw,e0,el,hd,hy.congr fun k => ?_,hη,?_⟩
    · rw [sub_sub_cancel, mul_div_cancel_left₀ _ (e0 k).ne']
    refine squeeze_zero' (.of_forall fun k => div_nonneg (hη k).le (sq_nonneg _)) ?_ el
    filter_upwards [small 3 (by linarith)] with k hk
    rw [div_le_iff₀ (pow_pos (e0 k) 2)]
    exact hk.trans_eq (by norm_num; ring)
  refine ⟨fun _ _ hf => A.one_message hx hf, A.profile hx ?_⟩
  filter_upwards [small (40*(4*x+1)) hK] with k hk
  refine (Real.rpow_le_rpow (hη k).le hk (gam_pos hx).le).trans_eq ?_
  rw [← Real.rpow_mul (e0 k).le, show 40*(4*x+1)*gam x = 2 by unfold gam; field_simp; ring]
  norm_num

end SparseLaw.Slightly
