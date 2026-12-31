module

public import SparseLaw.Dimer.Main
public import SparseLaw.Slightly.Infinity
public import SparseLaw.Slightly.Main

@[expose] public section


/-! # The mass outside the origin near d = 1

As ε ↓ 0 one has 1 - μ_{1+ε}({0}) = 2ε² + o(ε²) (`nonzero_mass`). For x > 0 this mass is at least the mass
outside the disk of squared radius 1 - ε x, which is ε² G(x) + o(ε²). For x > 1 the inequality
`Dimer.atom_le` gives

  log(1/(d q)) (1 - μ({0})) ≤ log(1/q) (1 - F(q)),   d = 1 + ε, q = 1 - ε x.

The two logarithms are ε (x-1) and ε x up to O(ε²). So the mass is at most (x/(x-1)) ε² G(x) + o(ε²). Now
let x → ∞ and use G(x) → 2. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace SparseLaw.Slightly
open SpectralEdge MatrixEdge

variable {μ : ℝ≥0 → Measure ℂ} [∀ d, IsProbabilityMeasure (μ d)]

/-- The rescaled mass outside the origin. -/
def off (μ : ℝ≥0 → Measure ℂ) (ε : ℝ) : ℝ := (ε^2)⁻¹ * (1 - (μ (1+ε).toNNReal).real {0})

/-- The inequality between the atom and F in normalized squared radius. -/
private lemma atom_radial {d : ℝ≥0} {ν : Measure ℂ} [IsProbabilityMeasure ν] (hd : 1 < (d:ℝ))
    (hw : ModelEdge.Weak d ν) {q : ℝ}
    (hq : 0 < q) (h1 : d*q < 1) : -Real.log (d*q) * (1 - ν.real {0}) ≤ -Real.log q * (1 - radial d ν q) := by
  have d0 := zero_lt_one.trans hd
  have p : 0 < (d:ℝ)*q := mul_pos d0 hq
  have h := Dimer.atom_le hd hw (Real.sqrt_pos.2 p) (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt p.le h1)
  rw [Real.sq_sqrt p.le, div_mul_cancel_left₀ d0.ne', Real.log_inv] at h
  rw [radial, ite_eq_right hq.not_gt]
  exact h

private lemma log_slope {f : ℝ → ℝ} {a : ℝ} (h : HasDerivAt f a 0) (h0 : f 0 = 1) :
    Tendsto (fun ε => ε⁻¹ * -Real.log (f ε)) (𝓝[>] 0) (𝓝 (-a)) := by
  have d := (h.log (by rw [h0]; exact one_ne_zero)).neg
  have t := (hasDerivAt_iff_tendsto_slope.1 d).mono_left
      (nhdsWithin_mono (0:ℝ) (s := Ioi 0) (t := {0}ᶜ) fun ε h => ne_of_gt (mem_Ioi.1 h))
  rw [h0, div_one] at t
  refine t.congr fun ε => ?_
  simp [slope_def_field, h0, div_eq_inv_mul]

/-- **The mass outside the origin.** -/
theorem nonzero_mass (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d)) : Tendsto (off μ) (𝓝[>] 0)
    (𝓝 2) := by
  have deg {ε : ℝ} (h : 0 < ε) : (((1+ε).toNNReal : ℝ≥0) : ℝ) = 1 + ε := Real.coe_toNNReal _ (by linarith)
  -- the lower bound
  have low (x : ℝ) : ∀ᶠ ε in 𝓝[>] (0:ℝ), tail μ ε x ≤ off μ ε := by
    have l : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < 1 - ε*x := by
      have : Tendsto (fun ε : ℝ => 1 - ε*x) (𝓝[>] 0) (𝓝 (1 - 0*x)) :=
        ((by fun_prop : Continuous fun ε : ℝ => 1 - ε*x).tendsto 0).mono_left nhdsWithin_le_nhds
      exact this.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [l, self_mem_nhdsWithin] with ε q (h : 0 < ε)
    refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) (by positivity)
    rw [radial_eq (by rw [deg h]; linarith)]
    refine measureReal_mono (singleton_subset_iff.2 ?_)
    simpa using q.le
  -- the upper bound
  have up {x : ℝ} (hx : 1 < x) : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (ε⁻¹ * -Real.log ((1+ε)*(1-ε*x))) * off μ ε ≤ (ε⁻¹ * -Real.log (1-ε*x)) * tail μ ε x := by
    have l : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < 1 - ε*x := by
      have : Tendsto (fun ε : ℝ => 1 - ε*x) (𝓝[>] 0) (𝓝 (1 - 0*x)) :=
        ((by fun_prop : Continuous fun ε : ℝ => 1 - ε*x).tendsto 0).mono_left nhdsWithin_le_nhds
      exact this.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [l, self_mem_nhdsWithin] with ε q (h : 0 < ε)
    have hd : 1 < (((1+ε).toNNReal : ℝ≥0) : ℝ) := by rw [deg h]; linarith
    have a := atom_radial hd (hμ _ hd) q (by rw [deg h]; nlinarith [mul_pos h h, mul_pos h (sub_pos.2 hx)])
    rw [deg h] at a
    have := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ ε⁻¹*(ε^2)⁻¹)
    unfold off tail
    linarith
  have s1 (x : ℝ) : Tendsto (fun ε : ℝ => ε⁻¹ * -Real.log ((1+ε)*(1-ε*x))) (𝓝[>] 0) (𝓝 (x-1)) := by
    have d : HasDerivAt (fun ε : ℝ => (1+ε)*(1-ε*x)) (1*(1-0*x) + (1+0)*(-(1*x))) 0 :=
      ((hasDerivAt_id' (0:ℝ)).const_add 1).mul (((hasDerivAt_id' (0:ℝ)).mul_const x).const_sub 1)
    have := log_slope d (by norm_num)
    rwa [show -(1*(1-0*x) + (1+0)*(-(1*x))) = x - 1 by ring] at this
  have s2 (x : ℝ) : Tendsto (fun ε : ℝ => ε⁻¹ * -Real.log (1-ε*x)) (𝓝[>] 0) (𝓝 x) := by
    have := log_slope (((hasDerivAt_id' (0:ℝ)).mul_const x).const_sub 1) (by norm_num)
    rwa [one_mul, neg_neg] at this
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨x, h, hx⟩ := ((G_infinity.eventually (lt_mem_nhds ha)).and (eventually_gt_atTop 0)).exists
    filter_upwards [low x, (profile_at hμ hx).eventually (lt_mem_nhds h)] with ε h1 h2 using h2.trans_le h1
  · have l : Tendsto (fun x : ℝ => x*2/(x-1)) atTop (𝓝 2) := by
      have t : Tendsto (fun x : ℝ => 2 + 2/(x-1)) atTop (𝓝 (2+0)) :=
        (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (-1) tendsto_id)).const_add 2
      rw [add_zero] at t
      refine t.congr' ((eventually_gt_atTop 1).mono fun x hx => ?_)
      have : x - 1 ≠ 0 := by linarith
      field_simp; ring
    obtain ⟨x, h, hx⟩ := ((l.eventually (gt_mem_nhds hb)).and (eventually_gt_atTop 1)).exists
    have x0 : 0 < x - 1 := by linarith
    have t := ((s2 x).mul (profile_at hμ (by linarith : 0 < x))).div (s1 x) x0.ne'
    have lt : x*G x/(x-1) < b := lt_of_le_of_lt (by gcongr; exact G_le_two (by linarith)) h
    filter_upwards [up hx, t.eventually (gt_mem_nhds lt), (s1 x).eventually (lt_mem_nhds x0)] with ε h1 h2 h3
    exact ((le_div_iff₀' h3).2 h1).trans_lt h2

end SparseLaw.Slightly
