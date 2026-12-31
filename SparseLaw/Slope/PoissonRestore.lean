module

public import SparseLaw.Slope.PoissonWeight

@[expose] public section


/-! # Restore the actual length in the harmonic identity -/
open MeasureTheory Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open PoissonLaw Survival Stationary
local notation "E" => ENNReal.ofReal
variable (L : Lists)

lemma restore_weight {t : ℝ} (p : 0 < t) :
    (∫⁻ y, E (L.weight (log (y*t))) ∂L.gain.law) =
      lengths L.d L.q L.r (H L.d L.vertex) t := by
  rw [gain,Length.distribution L.rp L.lt,lintegral_sum_measure]
  apply tsum_congr
  intro j
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_dirac' _ (by fun_prop)]
  have e : 0 < ((L.d:ℝ)*L.q)⁻¹ ^ j * t := mul_pos (pow_pos (inv_pos.mpr
    (mul_pos L.dp L.hq)) _) p
  congr 1
  change E (H L.d L.vertex (exp (log _))).toReal = _
  rw [Real.exp_log e,ENNReal.ofReal_toReal (L.finite_weight e.le)]

lemma multiplied {t x : ℝ} (h : 0 ≤ x) (p : 0 ≤ t) (v : t = 0 → x = 0) :
    (∫⁻ y, E (L.d:ℝ)*E (x*L.weight (log (y*t))) ∂L.gain.law) =
      E (L.d*x)*lengths L.d L.q L.r (H L.d L.vertex) t := by
  rcases p.eq_or_lt with i|i
  · simp [v i.symm]
  simp_rw [ENNReal.ofReal_mul h]
  rw [← L.restore_weight i,ENNReal.ofReal_mul L.dp.le,mul_assoc,← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

lemma inner (k : ℕ) (kp : 0 < k) (u : ℝ) {z : ℝ × ℝ} (s : 0 ≤ z.1) (w : 0 ≤ z.2) :
    E (L.d:ℝ)*(∫⁻ y, E (L.data.eval k L.weight u (z,y)) ∂L.gain.law) =
      shortStep L.d L.q L.s (H L.d L.vertex) (exp u) k z := by
  have d := L.dp
  have q := L.hq
  have a : 0 < A L.d L.q 1 z.1 z.2 (exp u) := by unfold A Q V; positivity
  have b : 0 ≤ B L.d L.q 1 z.1 z.2 (exp u) := by unfold B Q V; positivity
  have n (v : ℝ) : 0 ≤ L.weight v := ENNReal.toReal_nonneg
  obtain ⟨c,r,_⟩ := weights d q zero_le_one s w (exp_pos u)
  have g : B L.d L.q 1 z.1 z.2 (exp u) = 0 →
      cross L.d L.q 1 z.1 z.2 (exp u) ^ k = 0 := by
    intro e
    have v : 0 < Q L.d L.q 1 z.1 z.2 (exp u) := by unfold Q V; positivity
    have l := (div_eq_zero_iff.mp e).resolve_right v.ne'
    simp [cross,l,kp.ne']
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [Skipped.eval,Skipped.c,Skipped.b,Skipped.x,Skipped.y,data,
    ENNReal.ofReal_add (mul_nonneg (pow_nonneg c.le k) (n _))
      (mul_nonneg (pow_nonneg r k) (n _)),mul_add]
  rw [lintegral_add_left (by fun_prop),L.multiplied (pow_nonneg c.le k) a.le
    (fun e => (a.ne' e).elim),L.multiplied (pow_nonneg r k) b g]
  rfl

theorem evaluate (k : ℕ) (kp : 0 < k) (u : ℝ) :
    E (L.data.action k L.weight u) =
      shortOp L.d L.q L.s L.z k (H L.d L.vertex) (exp u) := by
  have n : ∀ᵐ z ∂L.data.μ, 0 ≤ L.data.eval k L.weight u z := by
    filter_upwards [L.data.valid] with z t
    obtain ⟨c,r,_⟩ := L.data.range u t.1 t.2.1
    exact add_nonneg (mul_nonneg (pow_nonneg c k) ENNReal.toReal_nonneg)
      (mul_nonneg (pow_nonneg r k) ENNReal.toReal_nonneg)
  rw [Skipped.action,ofReal_integral_eq_lintegral_ofReal (L.data.ieval k L.weight u) n]
  let f := fun z => E (L.data.eval k L.weight u z)
  change (∫⁻ z, f z ∂(E L.scale • L.both.prod L.gain.law)) = _
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_prod _ (L.data.meval k L.weight u).ennreal_ofReal.aemeasurable,
    scale,ENNReal.ofReal_div_of_pos (sub_pos.mpr L.lt),div_eq_mul_inv,mul_comm (E (L.d:ℝ)),
    mul_assoc,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,shortOp]
  apply congrArg (fun x : ℝ≥0∞ => (E (1-L.r))⁻¹*x)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae L.pair_nn] with z h
  exact L.inner k kp u h.1 h.2

end SparseLaw.Slope.LogInsert.Lists
