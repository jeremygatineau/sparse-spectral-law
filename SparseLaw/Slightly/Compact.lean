module

public import SparseLaw.Slightly.Bounds

@[expose] public section


/-! # Limit points of ε⁻¹ Law(X)

A message near d = 1 is small, except with a probability of order ε. The measures ε⁻¹ Law(X) are therefore
studied away from zero, on the compact space [0,∞]. A test function f is continuous on [0,∞], and f(x)/x has
a limit at zero. With the weight w(x) = x/(1+x), the measures ε⁻¹ w Law(X) have bounded mass. A subsequence
converges weakly, and division of its limit by w gives a measure ρ. The bound on ε⁻¹ E[1 - exp(-s X)] for
all s shows that ρ is finite and does not charge zero (`extract`, next file). -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly

/-- A function on [0,∞) with the value l at infinity, as a function on [0,∞]. -/
def lift (f : ℝ → ℝ) (l : ℝ) (x : ℝ≥0∞) : ℝ := if x = ∞ then l else f x.toReal

@[simp] lemma lift_top (f : ℝ → ℝ) (l : ℝ) : lift f l ∞ = l := ite_eq_left rfl
lemma lift_of (f : ℝ → ℝ) (l : ℝ) {x : ℝ≥0∞} (hx : x ≠ ∞) : lift f l x = f x.toReal := ite_eq_right hx
@[simp] lemma lift_real (f : ℝ → ℝ) (l : ℝ) {x : ℝ} (hx : 0 ≤ x) : lift f l (ENNReal.ofReal x) = f x := by
  rw [lift_of _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx]

lemma lift_cont {f : ℝ → ℝ} {l : ℝ} (hf : ContinuousOn f (Ici 0)) (hl : Tendsto f atTop (𝓝 l)) :
    Continuous (lift f l) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = ∞
  · subst hx
    rw [ContinuousAt, lift_top, Metric.tendsto_nhds]
    intro e he
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hl e he)
    filter_upwards [lt_mem_nhds (ENNReal.ofReal_lt_top (r := max N 0))] with y hy
    by_cases h : y = ∞
    · simpa [h] using he
    · rw [lift_of _ _ h]
      exact hN _ ((le_max_left _ _).trans ((ENNReal.ofReal_le_iff_le_toReal h).1 hy.le))
  · have c : ContinuousAt (fun y : ℝ≥0∞ => f y.toReal) x := by
      have := (hf x.toReal ENNReal.toReal_nonneg).tendsto
      exact this.comp (tendsto_nhdsWithin_iff.2 ⟨ENNReal.continuousAt_toReal hx,
          .of_forall fun _ => ENNReal.toReal_nonneg⟩)
    refine c.congr ?_
    filter_upwards [(isOpen_ne (x := (∞ : ℝ≥0∞))).mem_nhds hx] with y hy
    exact (lift_of _ _ hy).symm

/-- A test function: continuous on [0,∞], with a derivative at zero. -/
structure Test (f : ℝ → ℝ) (l : ℝ) : Prop where
  cont : ContinuousOn f (Ici 0)
  top : Tendsto f atTop (𝓝 l)
  zero : ∃ k, Tendsto (fun x => f x/x) (𝓝[>] 0) (𝓝 k)

/-- The weight x/(1+x). -/
def wt : ℝ → ℝ := fun x => x/(x+1)

lemma wt_top : Tendsto wt atTop (𝓝 1) := by
  have : Tendsto (fun x : ℝ => 1 - (x+1)⁻¹) atTop (𝓝 (1-0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id))
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have : x+1 ≠ 0 := by positivity
  simp only [wt]
  field_simp
  ring

lemma wt_cont : ContinuousOn wt (Ici 0) := by
  change ContinuousOn (fun x : ℝ => x/(x+1)) (Ici 0)
  have a : ContinuousOn (fun x : ℝ => x+1) (Ici 0) := by fun_prop
  exact continuousOn_id.div a fun x hx => (add_pos_of_nonneg_of_pos hx one_pos).ne'

lemma Test.at_zero {f : ℝ → ℝ} {l : ℝ} (h : Test f l) : f 0 = 0 := by
  obtain ⟨k, hk⟩ := h.zero
  have a : Tendsto (fun x : ℝ => f x/x*x) (𝓝[>] 0) (𝓝 (k*0)) :=
      hk.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
  have b : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := ((h.cont 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto
  rw [mul_zero] at a
  exact tendsto_nhds_unique b
      (a.congr' (eventually_nhdsWithin_of_forall fun x hx => div_mul_cancel₀ _ (ne_of_gt hx)))

/-- A test function is the product of the weight and a continuous function on [0,∞]. -/
lemma Test.ratio {f : ℝ → ℝ} {l : ℝ} (h : Test f l) :
    ∃ g : ℝ≥0∞ → ℝ, Continuous g ∧ (∀ x, g x * lift wt 1 x = lift f l x) ∧
      Tendsto (fun x => f x/x) (𝓝[>] 0) (𝓝 (g 0)) := by
  obtain ⟨k, hk⟩ := h.zero
  let g : ℝ → ℝ := fun x => if x = 0 then k else f x/x*(x+1)
  have away : ∀ x, 0 < x → g x = f x/x*(x+1) := fun x hx => ite_eq_right hx.ne'
  have cg : ContinuousOn g (Ici 0) := by
    intro x hx
    rcases (show 0 ≤ x from hx).eq_or_lt with rfl | hx
    · rw [← insert_Ioi, continuousWithinAt_insert_self, ContinuousWithinAt]
      have : Tendsto (fun x : ℝ => f x/x*(x+1)) (𝓝[>] 0) (𝓝 (k*(0+1))) :=
        hk.mul ((tendsto_id.mono_left nhdsWithin_le_nhds).add_const 1)
      rw [zero_add, mul_one] at this
      rw [show g 0 = k from ite_eq_left rfl]
      exact this.congr' (eventually_nhdsWithin_of_forall fun x hx => (away x hx).symm)
    · have c : ContinuousAt (fun x => f x/x*(x+1)) x :=
        ((h.cont.continuousAt (Ici_mem_nhds hx)).div continuousAt_id hx.ne').mul (by fun_prop)
      refine (c.congr ?_).continuousWithinAt
      filter_upwards [lt_mem_nhds hx] with y hy using (away y hy).symm
  have tg : Tendsto g atTop (𝓝 l) := by
    have : Tendsto (fun x => f x * (1 + x⁻¹)) atTop (𝓝 (l*(1+0))) :=
      h.top.mul (tendsto_inv_atTop_zero.const_add 1)
    rw [add_zero, mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [away x hx]
    field_simp
  refine ⟨lift g l, lift_cont cg tg, fun x => ?_, ?_⟩
  · by_cases hx : x = ∞
    · simp [hx]
    · rw [lift_of _ _ hx, lift_of _ _ hx, lift_of _ _ hx]
      rcases (ENNReal.toReal_nonneg (a := x)).eq_or_lt with h0 | h0
      · rw [← h0, h.at_zero]; simp [wt]
      · rw [away _ h0, wt]; field_simp
  · rwa [lift_of _ _ ENNReal.zero_ne_top, ENNReal.toReal_zero, show g 0 = k from ite_eq_left rfl]

lemma wt_test : Test wt 1 := by
  refine ⟨wt_cont, wt_top, 1, ?_⟩
  have : Tendsto (fun x : ℝ => (x+1)⁻¹) (𝓝[>] 0) (𝓝 ((0+1)⁻¹)) :=
    (((tendsto_id.mono_left nhdsWithin_le_nhds)).add_const 1).inv₀ (by norm_num)
  rw [zero_add, inv_one] at this
  refine this.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) => ?_)
  simp only [wt]; field_simp

/-- 1 - exp(-s x). -/
def one_sub_exp (s : ℝ) : ℝ → ℝ := fun x => 1 - Real.exp (-(s*x))

lemma exp_test {s : ℝ} (hs : 0 < s) : Test (one_sub_exp s) 1 ∧
    Tendsto (fun x => one_sub_exp s x/x) (𝓝[>] 0) (𝓝 s) := by
  have z : Tendsto (fun x => one_sub_exp s x/x) (𝓝[>] 0) (𝓝 s) := by
    have d : HasDerivAt (one_sub_exp s) s 0 := by
      have := ((((hasDerivAt_id (0:ℝ)).const_mul s).neg).exp).const_sub 1
      convert this using 1
      · rfl
      · simp
    have := d.tendsto_slope_zero_right
    refine this.congr fun x => ?_
    simp [one_sub_exp, div_eq_inv_mul]
  refine ⟨⟨by unfold one_sub_exp; fun_prop, ?_, s, z⟩, z⟩
  have : Tendsto (fun x => 1 - Real.exp (-(s*x))) atTop (𝓝 (1-0)) :=
    tendsto_const_nhds.sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hs))
  rwa [sub_zero] at this

end SparseLaw.Slightly
