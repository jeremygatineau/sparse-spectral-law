module

public import Mathlib.Algebra.Order.Chebyshev
public import SparseLaw.MessageLaw.Binomial
public import SparseLaw.MessageLaw.Round
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

noncomputable section
namespace SparseLaw.MessageLaw
open Stationary.Tree PoissonMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d : ℝ≥0} {v M : ℝ} {X U V : Ω → ℝ} {C Y : ℕ → Ω → ℝ}

/-- A common integrable majorant for the two tests and their Lipschitz factor. -/
lemma conditional_tests (S : Step μ d v X U V C) (hd : 1 < (d : ℝ))
    (hv : 0 < v) (hv' : v ≤ 1) (hM : 0 < M)
    (ix : Integrable (fun w => X w ^ 2) μ) (mx : (∫ w, X w ^ 2 ∂μ) ≤ M)
    (my : ∀ i, Measurable (Y i)) (hy : ∀ i, ∀ᵐ w ∂μ, 0 ≤ Y i w ∧ Y i w ≤ C i w)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (he : ∀ᵐ w ∂μ, |input C v d k w - input Y v d k w| ≤ t)
    {f : ℝ → ℝ} (mf : Measurable f) (hf : ∀ x, 0 ≤ x → |f x| ≤ 1 + x^2)
    (lip : ∀ x y, 0 ≤ x → 0 ≤ y → |f x - f y| ≤ (1+x+y)*|x-y|) :
    |∫ w, f (input Y v d k w) ∂μ| ≤ (4+2*M)*(1+(k:ℝ))^2 ∧
    |(∫ w, f (input Y v d k w) ∂μ) - ∫ w, f (input C v d k w) ∂μ| ≤
      t * ((4+2*M)*(1+(k:ℝ))^2) := by
  let B := fun w => 4 + 2*(k:ℝ) * ∑ i ∈ range k, C i w ^ 2
  have idc (i) := (S.children i).comp (show Measurable (fun x : ℝ => x^2) by fun_prop)
  have ic (i) : Integrable (fun w => C i w ^ 2) μ := (idc i).integrable_iff.mpr ix
  have isq := integrable_finsetSum (range k) fun i _ => ic i
  have ib : Integrable B μ := (integrable_const _).add (isq.const_mul _)
  have eb : (∫ w, B w ∂μ) ≤ (4+2*M)*(1+(k:ℝ))^2 := by
    unfold B
    rw [integral_add (integrable_const _) (isq.const_mul _), integral_const_mul,
      integral_finsetSum _ (fun i _ => ic i)]
    have hsum : (∑ i ∈ range k, ∫ w, C i w ^ 2 ∂μ) ≤ (k:ℝ)*M := by
      simpa using sum_le_sum (s := range k) fun i _ => (idc i).integral_eq.trans_le mx
    simp only [integral_const, probReal_univ, one_smul]
    refine (add_le_add_right (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*(k:ℝ))) _).trans ?_
    nlinarith [Nat.cast_nonneg (α := ℝ) k, mul_nonneg hM.le (Nat.cast_nonneg (α := ℝ) k)]
  let A := input C v d k
  let R := input Y v d k
  have bounds : ∀ᵐ w ∂μ, |f (R w)| ≤ B w ∧ |f (A w)| ≤ B w ∧
      |f (R w) - f (A w)| ≤ t * B w := by
    filter_upwards [ae_all_iff.mpr hy, he] with w hw herr
    have r0 : 0 ≤ R w := add_nonneg hv.le
      (div_nonneg (sum_nonneg fun i _ => (hw i).1) d.coe_nonneg)
    have ra : R w ≤ A w := add_le_add_right
      (div_le_div_of_nonneg_right (sum_le_sum fun i _ => (hw i).2) d.coe_nonneg) _
    have a0 := r0.trans ra
    let s := ∑ i ∈ range k, C i w
    have sn : 0 ≤ s := sum_nonneg fun i _ => (hw i).1.trans (hw i).2
    have au : A w ≤ 1 + s := add_le_add hv' (div_le_self sn hd.le)
    have cs : s^2 ≤ (k:ℝ) * ∑ i ∈ range k, C i w ^ 2 := by
      simpa only [card_range] using sq_sum_le_card_mul_sum_sq (s := range k) (f := fun i => C i w)
    have ab : 2 + A w ^ 2 ≤ B w := by
      unfold B
      nlinarith [pow_le_pow_left₀ a0 au 2, sq_nonneg (s-1)]
    refine ⟨(hf _ r0).trans ?_, (hf _ a0).trans ?_, ?_⟩
    · nlinarith [pow_le_pow_left₀ r0 ra 2]
    · linarith
    · rw [abs_sub_comm, mul_comm t]
      exact (lip _ _ a0 r0).trans (mul_le_mul (by nlinarith [sq_nonneg (A w-1)])
        herr (abs_nonneg _) (by linarith [sq_nonneg (A w)]))
  have mr : Measurable R := by unfold R input; fun_prop
  have mc := S.measurable
  have ma : Measurable A := by unfold A input; fun_prop
  have ir : Integrable (fun w => f (input Y v d k w)) μ := ib.mono' (mf.comp mr).aestronglyMeasurable
    (bounds.mono fun _ h => Real.norm_eq_abs _ ▸ h.1)
  have ia : Integrable (fun w => f (input C v d k w)) μ := ib.mono' (mf.comp ma).aestronglyMeasurable
    (bounds.mono fun _ h => Real.norm_eq_abs _ ▸ h.2.1)
  constructor
  · rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le ib (bounds.mono fun _ h =>
      (Real.norm_eq_abs _).trans_le h.1)).trans eb
  · rw [← integral_sub ir ia, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (ib.const_mul t) (bounds.mono fun _ h =>
      (Real.norm_eq_abs _).trans_le h.2.2)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left eb ht

end SparseLaw.MessageLaw
