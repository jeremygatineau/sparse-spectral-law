module

public import SparseLaw.Edge.Cubic
public import SparseLaw.Edge.Scaling
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! The cubic balance and the limit of the messages, with rates.

By `Edge/Scaling` the normalized messages X/m are solutions with |1-q| + δ + τ = O(|1-q| + η^(2/3)).
So the comparison of such solutions with W = `amplitude d` gives all statements with this error.

* `message_rate`, `input_rate`: X/m and V/m are close to W = S W, in every L^p.
* `cubic_balance_rate`: (η + (1-q) m)/m³ is the cubic mean E[s t Y], which is close to E[S'W · W²] = 1/(1-1/d).
  Likewise (1 - F_η(q))/m² = E[t Y] is close to E[S'W · W] = 1.
* `second_moment_rate`: E (X/m)² is close to E W² = d/(d-1).
* `window_rate`: at q = 1 + u ε², η = ε³ the number x = m/ε solves C x³ + u x = 1, where C is the
  first quotient. Roots of this cubic are stable in C, so the error is O(ε²), uniformly for bounded
  u. -/
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped NNReal
noncomputable section
namespace SparseLaw.AmplitudeEdge
open PoissonMoments Stationary Stationary.Tree

variable {d : ℝ≥0}

variable (hd : 1 < (d:ℝ))
include hd

/-- The cubic balance with rates. The first quotient is exactly the reduced cubic coefficient. -/
theorem cubic_balance_rate :
    (fun z : ℝ × ℝ => (z.2 + (1 - z.1) * mean d z.1 z.2) / mean d z.1 z.2 ^ 3 -
      1 / (1 - 1/(d:ℝ))) =O[edge] scale ∧
    (fun z : ℝ × ℝ => (1 - regularized d z.1 z.2) / mean d z.1 z.2 ^ 2 - 1) =O[edge] scale := by
  have dp : 0 < (d:ℝ) := by linarith
  have S := stationary_sol hd
  have W := amplitude_tame (l := edge) hd
  constructor
  · refine ((S.cubic_rate hd).trans (defect_scale hd)).congr' ?_ .rfl
    filter_upwards [S.balance hd, edge_pos] with z b h
    have m0 := (mean_pos h dp).ne'
    congr 1
    refine mul_left_cancel₀ (pow_ne_zero 2 m0) (b.symm.trans ?_)
    field_simp
    ring
  · have P := ((S.arm_profile hd false).mul_sub_mul (S.profile hd) S.tame (W.side dp false)).integral
    refine (P.trans (defect_scale hd)).congr' ?_ .rfl
    have c : Mean (poisson d) (fun w => side d false (amplitude d) w * amplitude d w) 1 :=
      mean_side_mul hd measurable_id
        ⟨(amplitude_limit hd).square.integrable one_le_two, (amplitude_limit hd).unit⟩
    filter_upwards [regularized_eq hd, edge_pos, ((S.arm_tame hd false).mul_one S.tame).integrable]
      with z r h i
    rw [integral_sub i c.int, c.eq, r, mul_div_cancel_left₀ _ (pow_ne_zero 2 (mean_pos h dp).ne')]

/-- The limit of the messages with a rate, in every L^p and for the pathwise tree coupling. -/
theorem message_rate (p : ℕ) :
    (fun z : ℝ × ℝ => lpNorm (fun w => stationary d z.1 z.2 w / mean d z.1 z.2 - amplitude d w) p
      (poisson d)) =O[edge] scale := by
  refine ((((stationary_sol hd).profile hd).bd p).trans (defect_scale hd)).congr' ?_ .rfl
  filter_upwards [edge_pos] with z h
  rw [amp_of_pos h]

/-- The same rate for the input V, whose branches carry W. -/
theorem input_rate (p : ℕ) :
    (fun z : ℝ × ℝ => lpNorm (fun w =>
      branchInput offspring d z.2 true (stationary d z.1 z.2) w / mean d z.1 z.2 - amplitude d w) p
      (poisson d)) =O[edge] scale := by
  refine ((((stationary_sol hd).arm_profile hd true).bd p).trans (defect_scale hd)).congr' ?_ .rfl
  filter_upwards [edge_pos] with z h
  refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
  filter_upwards [(amplitude_limit hd).fixed] with w e
  rw [arm_amp h, e]; rfl

/-- The second moment of X/m. -/
theorem second_moment_rate :
    (fun z => (∫ w, amp d z w ^ 2 ∂poisson d) - (d:ℝ)/(d-1)) =O[edge] scale := by
  have S := stationary_sol hd
  have W := amplitude_tame (l := edge) hd
  have P := ((S.profile hd).mul_sub_mul (S.profile hd) S.tame W).integral
  refine (P.trans (defect_scale hd)).congr' ?_ .rfl
  filter_upwards [(S.tame.mul S.tame).integrable] with z i
  rw [integral_sub i (by simpa only [pow_two] using (amplitude_limit hd).square.integrable_sq),
    ← amplitude_second_moment hd]
  simp only [pow_two]

/-! ### The window -/

omit hd in
/-- The error scale in the window. -/
lemma scale_window (u : ℝ) {ε : ℝ} (h : 0 < ε) : scale (1 + u*ε^2, ε^3) = (|u| + 1) * ε^2 := by
  have e : (ε^3) ^ (2/3 : ℝ) = ε^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h.le, ← Real.rpow_natCast]; norm_num
  rw [scale, e, show 1 - (1 + u*ε^2) = -(u * ε^2) by ring, abs_neg, abs_mul, abs_of_pos (pow_pos h 2)]
  ring

omit hd in
/-- The window approaches the edge, uniformly for bounded u. -/
lemma window_edge (M : ℝ) : Tendsto (fun x : ℝ × ℝ => (1 + x.2 * x.1^2, x.1^3))
    (𝓝[>] 0 ×ˢ 𝓟 (Set.Icc (-M) M)) edge := by
  have pos : ∀ᶠ x : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓟 (Set.Icc (-M) M), 0 < x.1 :=
    tendsto_fst.eventually self_mem_nhdsWithin
  have ε0 : Tendsto (fun x : ℝ × ℝ => x.1) (𝓝[>] 0 ×ˢ 𝓟 (Set.Icc (-M) M)) (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have b : Tendsto (fun x : ℝ × ℝ => x.2 * x.1^2) (𝓝[>] 0 ×ˢ 𝓟 (Set.Icc (-M) M)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (ε0.pow 2).const_mul M)
    filter_upwards [tendsto_snd.eventually (mem_principal_self (Set.Icc (-M) M))] with x hx
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg x.1)]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr hx) (sq_nonneg _)
  have b := b.const_add 1
  rw [add_zero] at b
  exact b.prodMk (tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using ε0.pow 3, pos.mono fun x hx => Set.mem_Ioi.mpr (pow_pos hx 3)⟩)

/-- The window with an O(ε²) error, uniformly for |u| ≤ M. -/
theorem window_rate (M : ℝ) : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ u ε f : ℝ, |u| ≤ M →
    0 < ε → ε < ρ → 0 < f → 1 / (1 - 1/(d:ℝ)) * f^3 + u * f = 1 →
      |mean d (1 + u*ε^2) (ε^3) / ε - f| ≤ C * ε^2 := by
  have dp : 0 < (d:ℝ) := by linarith
  set c := 1 / (1 - 1/(d:ℝ)) with hc
  have c1 : 1 ≤ c := by
    have : 1/(d:ℝ) < 1 := (div_lt_one dp).mpr hd
    exact (one_le_div (by linarith)).mpr (sub_le_self 1 (by positivity))
  obtain ⟨K, hK⟩ := (cubic_balance_rate hd).1.bound
  have small : Tendsto (fun z => K * ‖scale z‖) edge (𝓝 0) := by simpa using scale_zero.norm.const_mul K
  obtain ⟨ρ, ρ0, H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (eventually_prod_principal_iff.mp
    ((window_edge M).eventually (hK.and ((small.eventually (gt_mem_nhds one_half_pos)).and edge_pos))))
  refine ⟨2 * |K| * (M+1)*(M+1), ρ, ρ0, fun u ε f hu he hr hf cub => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H ⟨he, hr⟩ u (abs_le.mp hu)
  have m0 := mean_pos h3 dp
  rw [scale_window u he, Real.norm_of_nonneg (by positivity : 0 ≤ (|u| + 1) * ε^2)] at h1 h2
  simp only [Real.norm_eq_abs] at h1 m0
  set m := mean d (1 + u*ε^2) (ε^3)
  set k := (ε^3 + (1 - (1 + u*ε^2)) * m) / m^3 with hk
  have k0 : 1/2 ≤ k := by linarith [neg_abs_le (k - c)]
  have M0 : 0 ≤ M := (abs_nonneg u).trans hu
  have f1 : f ≤ M+1 := by
    by_contra! n
    have a : -(M*f) ≤ u*f := by
      have := mul_le_mul_of_nonneg_right (abs_le.mp hu).1 hf.le; linarith
    have b : f^3 ≤ c*f^3 := le_mul_of_one_le_left (by positivity) c1
    nlinarith [mul_pos hf hf, mul_nonneg M0 hf.le]
  have st := Window.stability (by linarith : 0 < k) hf (div_pos m0 he) cub (by
    rw [hk]; field_simp; ring)
  calc |m/ε - f| ≤ |c - k| * f / k := st
    _ ≤ |K| * ((M+1)*ε^2) * (M+1) / (1/2) := by
      rw [abs_sub_comm c k]
      gcongr
      exact h1.trans (by gcongr; exact le_abs_self K)
    _ = _ := by ring

end SparseLaw.AmplitudeEdge
