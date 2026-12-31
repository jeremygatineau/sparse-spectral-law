module

public import SparseLaw.Slightly.Moments
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Moments of a fixed law for c ≤ 0

At nonpositive growth all positive integer moments are finite. Truncate at
K. The reciprocal branch costs at most P(X₂ < δ) I + δ^(-k). In the sum
branch every mixed monomial is bounded in terms of lower moments, leaving
only two pure powers to absorb. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace SparseLaw.Slightly

variable {c γ : ℝ} {ν : Measure ℝ≥0∞} {X Y K : ℝ≥0∞}

private lemma absorb_high {I D E : ℝ≥0∞} (hI : I ≠ ∞) (hD : D ≠ ∞) (hE : E ≠ ∞) (h : I ≤ ENNReal.ofReal (1/3) *
    (ENNReal.ofReal (9/8) * (I+I) + E) + ENNReal.ofReal
        (2/3) * (ENNReal.ofReal (1/8) * I + D)) : I ≤ 4 * (E + D) := by
  lift I to NNReal using hI
  lift D to NNReal using hD
  lift E to NNReal using hE
  simp only [ENNReal.ofReal] at h
  norm_cast at h ⊢
  rw [← NNReal.coe_le_coe] at h ⊢
  push_cast [Real.coe_toNNReal (9/8) (by norm_num), Real.coe_toNNReal (1/3) (by norm_num),
      Real.coe_toNNReal (2/3) (by norm_num),
    Real.coe_toNNReal (1/8) (by norm_num)] at h ⊢
  linarith [D.coe_nonneg, E.coe_nonneg]

/-- One step for the moments. -/
private lemma Fixed.step (h : Fixed c ν) (hc : c ≤ 0) (h0 : 0 < γ) {g : ℝ≥0∞ → ℝ≥0∞} (mg : Measurable g)
    (ig : ∫⁻ X, g X ∂ν ≠ ∞)
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (add : ∀ K X Y, tr γ K (X+Y) ≤ ENNReal.ofReal (9/8) * (tr γ K X + tr γ K Y) + C *
        (g X * g Y)) : ∫⁻ X, X^γ ∂ν ≠ ∞ := by
  have := h.prob
  obtain ⟨δ, d0, d1, hδ⟩ := h.small (e := ENNReal.ofReal (1/8)) (by simp)
  have D : (δ⁻¹)^γ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg h0.le (ENNReal.inv_ne_top.2 d0.ne')
  have E : C * ((∫⁻ X, g X ∂ν) * ∫⁻ X, g X ∂ν) ≠ ∞ := ENNReal.mul_ne_top hC (ENNReal.mul_ne_top ig ig)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨E, D⟩))
    (untruncate (f := id) measurable_id fun n => absorb_high ?_ D E ?_)
  · refine ne_top_of_le_ne_top (b := (n:ℝ≥0∞)^γ) (ENNReal.rpow_ne_top_of_nonneg h0.le (by simp)) ?_
    exact (lintegral_mono fun X => ENNReal.rpow_le_rpow (min_le_right _ _) h0.le).trans (by simp)
  set I := ∫⁻ X, tr γ n X ∂ν
  have B := h.le_mix (f := tr γ n) tr_meas zero_lt_one fun s hs X => by
    have g1 : grow c s ≤ 1 := by
      rw [grow, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
          (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.le))
    rw [zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    exact ENNReal.rpow_le_rpow (min_le_min_right _ (mul_le_of_le_one_left' g1)) h0.le
  rw [sub_zero, div_one, ENNReal.ofReal_one, one_mul] at B
  have fst : ∫⁻ z, tr γ n z.1 ∂ν.prod ν = I := measurePreserving_fst.lintegral_comp tr_meas
  have snd : ∫⁻ z, tr γ n z.2 ∂ν.prod ν = I := measurePreserving_snd.lintegral_comp tr_meas
  have b1 : ∫⁻ z, tr γ n (z.1 + z.2) ∂ν.prod ν ≤ ENNReal.ofReal (9/8) * (I + I) + C * ((∫⁻ X, g X ∂ν) * ∫⁻ X,
      g X ∂ν) := by
    have m1 : Measurable fun z : ℝ≥0∞ × ℝ≥0∞ => tr γ n z.1 := tr_meas.comp measurable_fst
    have m2 : Measurable fun z : ℝ≥0∞ × ℝ≥0∞ => tr γ n z.2 := tr_meas.comp measurable_snd
    have m3 : Measurable fun z : ℝ≥0∞ × ℝ≥0∞ => g z.1 * g z.2 :=
        (mg.comp measurable_fst).mul (mg.comp measurable_snd)
    have le : ∫⁻ z, tr γ n (z.1 + z.2) ∂ν.prod ν ≤
        ∫⁻ z, (ENNReal.ofReal (9/8) * (tr γ n z.1 + tr γ n z.2) + C * (g z.1 * g z.2)) ∂ν.prod ν := by
      refine lintegral_mono fun z => ?_
      exact add n z.1 z.2
    refine le.trans (le_of_eq ?_)
    have m4 : Measurable fun z : ℝ≥0∞ × ℝ≥0∞ => tr γ n z.1 + tr γ n z.2 := m1.add m2
    rw [lintegral_add_left (m4.const_mul _), lintegral_const_mul _ m4, lintegral_const_mul _ m3,
        lintegral_add_left m1,
      lintegral_prod_mul mg.aemeasurable mg.aemeasurable, fst, snd]
  have b2 : ∫⁻ z, tr γ n (har z.1 z.2) ∂ν.prod ν ≤ ENNReal.ofReal (1/8) * I + (δ⁻¹)^γ :=
      (tr_cut (ν := ν) (K := n) h0 (g := fun z => har z.1 z.2) measurable_id
        (fun z => har_le_left) (fun z => har_le_right) δ).trans
    (add_le_add (mul_le_mul hδ le_rfl zero_le zero_le) le_rfl)
  exact B.trans (add_le_add (mul_le_mul le_rfl b1 zero_le zero_le) (mul_le_mul le_rfl b2 zero_le zero_le))

private lemma cut_add : min (X+Y) K ≤ min X K + min Y K := by
  simpa [tr] using tr_add (X := X) (Y := Y) (K := K) one_pos le_rfl

/-- Every integer moment is finite at nonpositive growth. -/
theorem Fixed.all_moments (h : Fixed c ν) (hc : c ≤ 0) (n : ℕ) :
    ∫⁻ X, X^n ∂ν ≠ ∞ := by
  have := h.prob
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ n =>
      let g := fun X : ℝ≥0∞ => ∑ i ∈ Finset.range (n+1), X^i
      let C := ∑ i ∈ Finset.range n, ((n+1).choose (i+1) : ℝ≥0∞)
      have m : Measurable g := by unfold g; fun_prop
      have ig : ∫⁻ X, g X ∂ν ≠ ∞ := by
        unfold g
        rw [lintegral_finsetSum _ fun i _ => by fun_prop]
        exact (ENNReal.sum_lt_top.mpr fun i hi => (ih i (Finset.mem_range.mp hi)).lt_top).ne
      have c0 : C ≠ ∞ := (ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.natCast_lt_top _).ne
      have one : 1 ≤ ENNReal.ofReal (9/8) := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
      have step := h.step hc (show 0 < ((n+1:ℕ):ℝ) by positivity) m ig c0
      simp only [tr, ENNReal.rpow_natCast] at step
      apply step
      intro K X Y
      have low (a : ℝ≥0∞) (i : ℕ) (hi : i < n+1) : min a K ^ i ≤ g a :=
        (pow_le_pow_left' (min_le_left _ _) i).trans
          (Finset.single_le_sum (f := fun j => a^j) (fun _ _ => zero_le) (Finset.mem_range.mpr hi))
      have mixed :
          (∑ i ∈ Finset.range n, min X K ^ (i+1) * min Y K ^ (n+1-(i+1)) *
            ((n+1).choose (i+1) : ℝ≥0∞)) ≤ C * (g X * g Y) := by
        unfold C
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i hi
        have := Finset.mem_range.mp hi
        rw [mul_comm _ (((n+1).choose (i+1)) : ℝ≥0∞)]
        exact mul_le_mul_right (mul_le_mul (low X _ (by omega)) (low Y _ (by omega)) zero_le zero_le) _
      refine (pow_le_pow_left' cut_add (n+1)).trans ?_
      rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_self, Nat.choose_self, Nat.choose_zero_right, Nat.sub_zero,
        Nat.cast_one, pow_zero, one_mul, mul_one]
      rw [add_assoc, add_comm (min Y K ^ (n+1)),add_comm]
      exact add_le_add (le_mul_of_one_le_left' one) mixed

theorem Fixed.fourth (h : Fixed c ν) (hc : c ≤ 0) : ∫⁻ X, X^4 ∂ν ≠ ∞ :=
  h.all_moments hc 4

/-- The moments of a law on (0,∞). -/
def mo (ν : Measure ℝ≥0∞) (k : ℕ) : ℝ := ∫ X, X.toReal^k ∂ν

lemma Fixed.mo_int (h : Fixed c ν) (hc : c ≤ 0) (k : ℕ) :
    Integrable (fun X => X.toReal^k) ν := by
  refine ⟨(by fun_prop : Measurable fun X : ℝ≥0∞ => X.toReal^k).aestronglyMeasurable, ?_⟩
  refine (lintegral_mono fun X => ?_).trans_lt (h.all_moments hc k).lt_top
  rw [← ofReal_norm, Real.norm_of_nonneg (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg]
  gcongr; exact ENNReal.ofReal_toReal_le

/-- The equation for a moment. -/
theorem Fixed.mo_eq (h : Fixed c ν) (hc : c ≤ 0) (k : ℕ) : (3 - k*c) * mo ν k =
    ∫ z, (z.1.toReal + z.2.toReal)^k ∂ν.prod ν + 2 * ∫ z,
        (z.1.toReal/(1+z.1.toReal*z.2.toReal))^k ∂ν.prod ν := by
  have := h.prob
  have mk : Measurable fun X : ℝ≥0∞ => X.toReal^k := by fun_prop
  have hkc : (k:ℝ)*c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos k.cast_nonneg hc
  have n : ∀ᵐ X ∂ν, X ≠ 0 ∧ X ≠ ∞ := by
    have a : ∀ᵐ X ∂ν, X ≠ 0 := by simpa [ae_iff] using h.zero
    have b : ∀ᵐ X ∂ν, X ≠ ∞ := by simpa [ae_iff] using h.top
    exact a.and b
  have nn : ∀ᵐ z ∂ν.prod ν, (z.1 ≠ 0 ∧ z.1 ≠ ∞) ∧ (z.2 ≠ 0 ∧ z.2 ≠ ∞) :=
    (Measure.quasiMeasurePreserving_fst.ae n).and (Measure.quasiMeasurePreserving_snd.ae n)
  have ex : ∫ s, Real.exp (k*c/3*s) ∂expo = 1/(1-k*c/3) := by
    have e : (fun s : ℝ => Real.exp (-s) * Real.exp (k*c/3*s)) = fun s => Real.exp ((k*c/3-1)*s) := by
      funext s; rw [← Real.exp_add]; congr 1; ring
    rw [expo_integral, e, integral_exp_mul_Ioi (by linarith), mul_zero, Real.exp_zero, ← neg_sub 1 (k*c/3),
        neg_div_neg_eq]
  have E : mo ν k = 1/(1-k*c/3) * ∫ O, O.toReal^k ∂mix ν := by
    rw [mo]
    conv_lhs => rw [← h.eq]
    rw [integral_map step_meas.aemeasurable mk.aestronglyMeasurable, ← ex, ← integral_prod_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [ENNReal.toReal_mul, grow, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_pow,
        ← Real.exp_nat_mul]
    congr 2; ring
  have i1 : Integrable (fun z : ℝ≥0∞ × ℝ≥0∞ => z.1.toReal^k) (ν.prod ν) := (h.mo_int hc k).comp_fst ν
  have i2 : Integrable (fun z : ℝ≥0∞ × ℝ≥0∞ => z.2.toReal^k) (ν.prod ν) := (h.mo_int hc k).comp_snd ν
  have j1 : Integrable (fun z : ℝ≥0∞ × ℝ≥0∞ => (z.1+z.2).toReal^k) (ν.prod ν) := by
    refine ((i1.add i2).const_mul (2^(k-1))).mono' (mk.comp add_meas).aestronglyMeasurable
        (nn.mono fun z hz => ?_)
    rw [Real.norm_of_nonneg (by positivity), ENNReal.toReal_add hz.1.2 hz.2.2]
    exact add_pow_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg k
  have j2 : Integrable (fun z : ℝ≥0∞ × ℝ≥0∞ => (har z.1 z.2).toReal^k) (ν.prod ν) := by
    refine i1.mono' (mk.comp har_meas).aestronglyMeasurable (nn.mono fun z hz => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exacts [hz.1.2, har_le_left]
  have e1 : ∫ z, (z.1+z.2).toReal^k ∂ν.prod ν = ∫ z, (z.1.toReal + z.2.toReal)^k ∂ν.prod ν :=
    integral_congr_ae (nn.mono fun z hz => by simp only [ENNReal.toReal_add hz.1.2 hz.2.2])
  have e2 : ∫ z, (har z.1 z.2).toReal^k ∂ν.prod ν = ∫ z, (z.1.toReal/(1+z.1.toReal*z.2.toReal))^k ∂ν.prod ν :=
    integral_congr_ae (nn.mono fun z hz => by
      have x0 := ENNReal.toReal_pos hz.1.1 hz.1.2
      have y0 := ENNReal.toReal_pos hz.2.1 hz.2.2
      simp only [har]
      rw [ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.inv_ne_top.2 hz.1.1) hz.2.2, ENNReal.toReal_inv]
      congr 1; field_simp)
  rw [E, mix_integral mk j1 j2, e1, e2]
  have a : 1 - k*c/3 ≠ 0 := by linarith
  have b : 3 - k*c ≠ 0 := by linarith
  field_simp

end SparseLaw.Slightly
