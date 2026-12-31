module

public import SparseLaw.Slightly.Fixed

@[expose] public section


/-! # Small moments of a fixed law

A fixed law has finite moments E X^γ and E X^(-γ) for small γ > 0 (`Fixed.moment`). For the truncated moment
I = E min(X,K)^γ, the sum X₁ + X₂ contributes at most 2 I, with probability 1/3. The operation 1/(1/X₁ + X₂)
contributes at most P(X₂ < δ) I + δ^(-γ), since it is at most X₁ and at most 1/X₂. The edge factor has a
mean close to one. So I ≤ (9/10) I + C with C independent of K. The argument for 1/X is the same. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly

variable {c γ t s : ℝ} {ν : Measure ℝ≥0∞} {X Y K : ℝ≥0∞}

/-- Integrals over a fixed law. -/
lemma Fixed.lintegral (h : Fixed c ν) {f : ℝ≥0∞ → ℝ≥0∞} (mf : Measurable f) : ∫⁻ X, f X ∂ν =
    ∫⁻ s, (ENNReal.ofReal (1/3) * ∫⁻ z, f (grow c s * (z.1 + z.2)) ∂ν.prod ν +
      ENNReal.ofReal (2/3) * ∫⁻ z, f (grow c s * har z.1 z.2) ∂ν.prod ν) ∂expo := by
  have := h.prob
  conv_lhs => rw [← h.eq]
  have ms : Measurable fun z : ℝ × ℝ≥0∞ => f (grow c z.1 * z.2) := mf.comp step_meas
  rw [lintegral_map mf step_meas, lintegral_prod _ ms.aemeasurable]
  refine lintegral_congr fun s => ?_
  have m : Measurable fun X => f (grow c s * X) := mf.comp (measurable_id.const_mul _)
  rw [mix, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_map m add_meas,
      lintegral_map m har_meas]
  rfl

/-- The moment generating function of the exponential law. -/
lemma expo_mgf {κ : ℝ} (hκ : κ < 1) : ∫⁻ s, ENNReal.ofReal (Real.exp (κ*s)) ∂expo = ENNReal.ofReal
    (1/(1-κ)) := by
  have e : (fun s : ℝ => Real.exp (-s) * Real.exp (κ*s)) = fun s => Real.exp ((κ-1)*s) := by
    funext s; rw [← Real.exp_add]; congr 1; ring
  have i : Integrable (fun s => Real.exp (κ*s)) expo := by
    rw [expo_integrable, e]; exact integrableOn_exp_mul_Ioi (by linarith) 0
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun s => (Real.exp_pos _).le), expo_integral, e,
    integral_exp_mul_Ioi (by linarith), mul_zero, Real.exp_zero, ← neg_sub 1 κ, neg_div_neg_eq]

/-- An upper bound for a function that is almost homogeneous. -/
lemma Fixed.le_mix (h : Fixed c ν) {f : ℝ≥0∞ → ℝ≥0∞} (mf : Measurable f) {κ : ℝ} (hκ : κ < 1)
    (hf : ∀ s, 0 < s → ∀ X, f (grow c s * X) ≤ ENNReal.ofReal (Real.exp (κ*s)) * f X) : ∫⁻ X, f X ∂ν ≤
    ENNReal.ofReal (1/(1-κ)) * (ENNReal.ofReal (1/3) * ∫⁻ z, f (z.1 + z.2) ∂ν.prod ν +
      ENNReal.ofReal (2/3) * ∫⁻ z, f (har z.1 z.2) ∂ν.prod ν) := by
  have m : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (κ*s)) := by fun_prop
  rw [h.lintegral mf, ← expo_mgf hκ, ← lintegral_mul_const _ m]
  refine lintegral_mono_ae (expo_pos.mono fun s hs => ?_)
  have m1 : Measurable fun z : ℝ≥0∞ × ℝ≥0∞ => f (z.1 + z.2) := mf.comp add_meas
  have m2 : Measurable fun z : ℝ≥0∞ × ℝ≥0∞ => f (har z.1 z.2) := mf.comp har_meas
  rw [mul_add, mul_left_comm, mul_left_comm (ENNReal.ofReal (Real.exp _)), ← lintegral_const_mul _ m1,
      ← lintegral_const_mul _ m2]
  gcongr <;> exact hf s hs _

lemma har_le_left : har X Y ≤ X := by
  rw [har]; exact (ENNReal.inv_le_inv.2 le_self_add).trans (inv_inv X).le
lemma har_le_right : har X Y ≤ Y⁻¹ := ENNReal.inv_le_inv.2 le_add_self

/-- A fixed law has little mass near zero. -/
lemma Fixed.small (h : Fixed c ν) {e : ℝ≥0∞} (he : 0 < e) : ∃ δ : ℝ≥0∞, 0 < δ ∧ δ ≠ ∞ ∧ ν (Iio δ) ≤ e := by
  have := h.prob
  have T := tendsto_measure_iInter_atTop (μ := ν) (s := fun n : ℕ => Iio ((n:ℝ≥0∞)+1)⁻¹)
      (fun n => measurableSet_Iio.nullMeasurableSet)
    (fun a b l => Iio_subset_Iio (ENNReal.inv_le_inv.2 (by gcongr))) ⟨0, measure_ne_top _ _⟩
  have z : ⋂ n : ℕ, Iio ((n:ℝ≥0∞)+1)⁻¹ = {0} := by
    ext X
    simp only [mem_iInter, mem_Iio, mem_singleton_iff]
    refine ⟨fun H => ?_, fun H n => by simp [H]⟩
    by_contra n0
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt n0
    exact absurd ((H n).trans_le (ENNReal.inv_le_inv.2 le_self_add)) hn.not_gt
  rw [z, h.zero] at T
  obtain ⟨n, hn⟩ := (T.eventually (ge_mem_nhds he)).exists
  exact ⟨((n:ℝ≥0∞)+1)⁻¹, by simp, by simp, hn⟩

/-- The truncated power. -/
def tr (γ : ℝ) (K X : ℝ≥0∞) : ℝ≥0∞ := (min X K)^γ

lemma tr_meas : Measurable (tr γ K) := (measurable_id.min measurable_const).pow_const _

lemma tr_add (h0 : 0 < γ) (h1 : γ ≤ 1) : tr γ K (X + Y) ≤ tr γ K X + tr γ K Y := by
  refine le_trans (ENNReal.rpow_le_rpow ?_ h0.le) (ENNReal.rpow_add_le_add_rpow _ _ h0.le h1)
  rcases le_total X K with a | a
  · rcases le_total Y K with b | b
    · rw [min_eq_left a, min_eq_left b]; exact min_le_left _ _
    · rw [min_eq_right b]; exact (min_le_right _ _).trans le_add_self
  · rw [min_eq_right a]; exact (min_le_right _ _).trans le_self_add

private lemma tr_mul (h0 : 0 < γ) {g : ℝ≥0∞} (hs : 0 < s) (hg : g ≤ ENNReal.ofReal (Real.exp (|c|/3*s))) :
    tr γ K (g * X) ≤ ENNReal.ofReal (Real.exp (|c|/3*γ*s)) * tr γ K X := by
  have e : ENNReal.ofReal (Real.exp (|c|/3*γ*s)) = ENNReal.ofReal (Real.exp (|c|/3*s))^γ := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 2; ring
  rw [e, tr, tr, ← ENNReal.mul_rpow_of_nonneg _ _ h0.le]
  refine ENNReal.rpow_le_rpow ?_ h0.le
  have one : 1 ≤ ENNReal.ofReal (Real.exp (|c|/3*s)) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  rcases le_total X K with a | a
  · rw [min_eq_left a]; exact (min_le_left _ _).trans (by gcongr)
  · rw [min_eq_right a]; exact (min_le_right _ _).trans (le_mul_of_one_le_left' one)

private lemma grow_le (hs : 0 < s) : grow c s ≤ ENNReal.ofReal (Real.exp (|c|/3*s)) ∧
    (grow c s)⁻¹ ≤ ENNReal.ofReal (Real.exp (|c|/3*s)) := by
  constructor
  · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by gcongr; exact le_abs_self c))
  · rw [grow, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_right (neg_abs_le c) hs.le
    linarith

/-- An operation that is at most X and at most 1/Y. -/
lemma tr_cut [IsProbabilityMeasure ν] (h0 : 0 < γ) {g : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞} {f : ℝ≥0∞ → ℝ≥0∞}
    (mf : Measurable f)
    (g1 : ∀ z, g z ≤ f z.1) (g2 : ∀ z, g z ≤ z.2⁻¹) (δ : ℝ≥0∞) :
    ∫⁻ z, tr γ K (g z) ∂ν.prod ν ≤ ν (Iio δ) * ∫⁻ X, tr γ K (f X) ∂ν + (δ⁻¹)^γ := by
  have m : Measurable fun X => tr γ K (f X) := tr_meas.comp mf
  calc ∫⁻ z, tr γ K (g z) ∂ν.prod ν ≤ ∫⁻ z,
      (tr γ K (f z.1) * (Iio δ).indicator 1 z.2 + (δ⁻¹)^γ) ∂ν.prod ν := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z.2 < δ
        · refine le_trans (ENNReal.rpow_le_rpow (min_le_min_right _ (g1 z)) h0.le) ?_
          simp [hz, tr]
        · refine le_trans (ENNReal.rpow_le_rpow ((min_le_left _ _).trans ((g2 z).trans
            (ENNReal.inv_le_inv.2 (not_lt.1 hz)))) h0.le) le_add_self
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_prod_mul m.aemeasurable
          (measurable_one.indicator measurableSet_Iio).aemeasurable, lintegral_indicator_one measurableSet_Iio,
          lintegral_const,
          measure_univ, mul_one, mul_comm]

private lemma absorb {I D : ℝ≥0∞} (hI : I ≠ ∞) (hD : D ≠ ∞) (h : I ≤ ENNReal.ofReal (6/5) *
    (ENNReal.ofReal (1/3) * (I+I) + ENNReal.ofReal (2/3) * (ENNReal.ofReal (1/8) * I + D))) : I ≤ 10 * D := by
  lift I to NNReal using hI
  lift D to NNReal using hD
  simp only [ENNReal.ofReal] at h
  norm_cast at h ⊢
  rw [← NNReal.coe_le_coe] at h ⊢
  push_cast [Real.coe_toNNReal (6/5) (by norm_num), Real.coe_toNNReal (1/3) (by norm_num),
      Real.coe_toNNReal (2/3) (by norm_num),
    Real.coe_toNNReal (1/8) (by norm_num)] at h ⊢
  linarith [D.coe_nonneg]

private lemma absorb' {I J D : ℝ≥0∞} (hI : I ≠ ∞) (hJ : J ≠ ∞) (hD : D ≠ ∞) (h : I ≤ ENNReal.ofReal (6/5) *
    (ENNReal.ofReal (1/3) * (ENNReal.ofReal (1/8) * I + D) + ENNReal.ofReal (2/3) *
        (I + J))) : I ≤ 10 * (D + J) := by
  lift I to NNReal using hI
  lift D to NNReal using hD
  lift J to NNReal using hJ
  simp only [ENNReal.ofReal] at h
  norm_cast at h ⊢
  rw [← NNReal.coe_le_coe] at h ⊢
  push_cast [Real.coe_toNNReal (6/5) (by norm_num), Real.coe_toNNReal (1/3) (by norm_num),
      Real.coe_toNNReal (2/3) (by norm_num),
    Real.coe_toNNReal (1/8) (by norm_num)] at h ⊢
  linarith [D.coe_nonneg, J.coe_nonneg]

/-- Removal of the truncation. -/
lemma untruncate {f : ℝ≥0∞ → ℝ≥0∞} (mf : Measurable f) {C : ℝ≥0∞}
    (h : ∀ n : ℕ, ∫⁻ X, tr γ n (f X) ∂ν ≤ C) : ∫⁻ X, (f X)^γ ∂ν ≤ C := by
  have L X : liminf (fun n : ℕ => tr γ n (f X)) atTop = (f X)^γ := by
    refine Tendsto.liminf_eq ((ENNReal.continuous_rpow_const.tendsto _).comp ?_)
    have := (tendsto_const_nhds (x := f X)).min ENNReal.tendsto_nat_nhds_top
    rwa [min_top_right] at this
  calc ∫⁻ X, (f X)^γ ∂ν = ∫⁻ X, liminf (fun n : ℕ => tr γ n (f X)) atTop ∂ν := by simp only [L]
    _ ≤ liminf (fun n : ℕ => ∫⁻ X, tr γ n (f X) ∂ν) atTop := lintegral_liminf_le fun n => tr_meas.comp mf
    _ ≤ C := liminf_le_of_le (by isBoundedDefault) fun b hb => by
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (h n)

/-- **Small moments.** -/
theorem Fixed.moment (h : Fixed c ν) (h0 : 0 < γ) (h1 : γ ≤ 1) (hc : |c| * γ ≤ 1/2) :
    ∫⁻ X, X^γ ∂ν ≠ ∞ ∧ ∫⁻ X, (X⁻¹)^γ ∂ν ≠ ∞ := by
  have := h.prob
  have fin {f : ℝ≥0∞ → ℝ≥0∞} (n : ℕ) : ∫⁻ X, tr γ n (f X) ∂ν ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := (n:ℝ≥0∞)^γ) (ENNReal.rpow_ne_top_of_nonneg h0.le (by simp)) ?_
    exact (lintegral_mono fun X => ENNReal.rpow_le_rpow (min_le_right _ _) h0.le).trans (by simp)
  have κ : |c|/3*γ < 1 := by linarith
  have W : ENNReal.ofReal (1/(1-|c|/3*γ)) ≤ ENNReal.ofReal (6/5) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  obtain ⟨δ, d0, d1, hδ⟩ := h.small (e := ENNReal.ofReal (1/8)) (by simp)
  have D : (δ⁻¹)^γ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg h0.le (ENNReal.inv_ne_top.2 d0.ne')
  have fst (f : ℝ≥0∞ → ℝ≥0∞) (mf : Measurable f) : ∫⁻ z, f z.1 ∂ν.prod ν = ∫⁻ X, f X ∂ν :=
    measurePreserving_fst.lintegral_comp mf
  have snd (f : ℝ≥0∞ → ℝ≥0∞) (mf : Measurable f) : ∫⁻ z, f z.2 ∂ν.prod ν = ∫⁻ X, f X ∂ν :=
    measurePreserving_snd.lintegral_comp mf
  have A : ∫⁻ X, X^γ ∂ν ≤ 10 * (δ⁻¹)^γ := by
    refine untruncate (f := id) measurable_id fun n => absorb (fin n) D ?_
    set I := ∫⁻ X, tr γ n (id X) ∂ν
    have B := h.le_mix (f := tr γ n) tr_meas κ fun s hs X => tr_mul h0 hs (grow_le hs).1
    have b1 : ∫⁻ z, tr γ n (z.1 + z.2) ∂ν.prod ν ≤ I + I := by
      have m : Measurable fun z : ℝ≥0∞ × ℝ≥0∞ => tr γ n z.1 := tr_meas.comp measurable_fst
      refine (lintegral_mono fun z => tr_add h0 h1).trans ?_
      rw [lintegral_add_left m, fst _ tr_meas, snd _ tr_meas]
      exact le_rfl
    have b2 := (tr_cut (ν := ν) (K := n) h0 (g := fun z => har z.1 z.2) measurable_id
      (fun z => har_le_left) (fun z => har_le_right) δ).trans
      (add_le_add (mul_le_mul hδ le_rfl zero_le zero_le) le_rfl)
    exact B.trans (by gcongr)
  have A' := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) D) A
  refine ⟨A', ne_top_of_le_ne_top (b := 10 * ((δ⁻¹)^γ + ∫⁻ X,
      X^γ ∂ν)) (ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨D, A'⟩)) ?_⟩
  refine untruncate (f := fun X => X⁻¹) measurable_inv fun n => absorb' (fin n) A' D ?_
  set I := ∫⁻ X, tr γ n X⁻¹ ∂ν
  have mi : Measurable fun X => tr γ n X⁻¹ := tr_meas.comp measurable_inv
  have B := h.le_mix (f := fun X => tr γ n X⁻¹) mi κ fun s hs X => by
    rw [ENNReal.mul_inv (.inl grow_ne_zero) (.inl grow_ne_top)]
    exact tr_mul h0 hs (grow_le hs).2
  have b1 : ∫⁻ z, tr γ n (har z.1 z.2)⁻¹ ∂ν.prod ν ≤ I + ∫⁻ X, X^γ ∂ν := by
    have m : Measurable fun z : ℝ≥0∞ × ℝ≥0∞ => tr γ n z.1⁻¹ := mi.comp measurable_fst
    have le (z : ℝ≥0∞ × ℝ≥0∞) : tr γ n (har z.1 z.2)⁻¹ ≤ tr γ n z.1⁻¹ + tr γ n z.2 := by
        rw [har, inv_inv]; exact tr_add h0 h1
    refine (lintegral_mono le).trans ?_
    rw [lintegral_add_left m, fst _ mi, snd _ tr_meas]
    exact add_le_add le_rfl (lintegral_mono fun X => ENNReal.rpow_le_rpow (min_le_left _ _) h0.le)
  have b2 := (tr_cut (ν := ν) (K := n) h0 (g := fun z => (z.1 + z.2)⁻¹) measurable_inv
    (fun z => ENNReal.inv_le_inv.2 le_self_add) (fun z => ENNReal.inv_le_inv.2 le_add_self) δ).trans
      (add_le_add (mul_le_mul hδ le_rfl zero_le zero_le) le_rfl)
  exact B.trans (by gcongr)

end SparseLaw.Slightly
