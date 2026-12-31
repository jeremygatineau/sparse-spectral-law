module

public import SparseLaw.Slightly.Integrand
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The limit equation

Let ρ be a limit point of ε⁻¹ Law(X) at d = 1 + ε, q = 1 - ε x. With A(s) = ρ(1 - exp(-s X)), B(t) =
ρ(exp(-t/X)) and S exponential, the closed equation for one message, divided by ε², becomes

  ρ(X/(X+t)) + (x-1) ρ(t X/(X+t)²) = E[A(S t) B(S t) + A(S/t)²/2]   for every t > 0

(`limit_equation`). The first order terms cancel, because d q = 1 + O(ε). -/
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace SparseLaw.Slightly
open Stationary

/-- A(s) = ρ(1 - exp(-s X)). -/
def Al (ρ : Measure ℝ≥0∞) (s : ℝ) : ℝ := ∫ y, lift (one_sub_exp s) 1 y ∂ρ
/-- B(t) = ρ(exp(-t/X)). -/
def Be (ρ : Measure ℝ≥0∞) (t : ℝ) : ℝ := ∫ y, lift (Pt t) 1 y ∂ρ

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} {p : ∀ k, Inputs (Ω k)}
  {d : ℕ → ℝ≥0} {q ε η : ℕ → ℝ} {x t : ℝ}

namespace Approach
variable (A : Approach μ p d q ε η x) {ρ : Measure ℝ≥0∞} (ht : 0 < t)
  (conv : ∀ f l, Test f l → Tendsto (fun k => (ε k)⁻¹ * ∫ i, f ((p k).X (q k) i) ∂μ k) atTop (𝓝 (∫ y,
      lift f l y ∂ρ)))
include A

lemma good (hx : 0 < x) (ht : 0 < t) :
    ∀ᶠ k in atTop, (∀ᵐ i ∂μ k, 0 < (p k).X (q k) i) ∧ Good (μ k) ((p k).X (q k)) (d k) (q k) (η k) (ε k)
        (2*(4*x+1)) t := by
  filter_upwards [A.small (e := min 1 (1/(2*t))) (by positivity) hx, A.bounds hx one_pos] with k ⟨e1, q1, q2,
      h1, _, _⟩ B
  have e0 := A.eps k
  have e2 : (ε k)^2 ≤ ε k := by nlinarith
  have h2 : η k ≤ 1 * (ε k)^2 := h1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  have h3 : η k ≤ 1/(2*t) * 1 :=
      h1.trans (mul_le_mul (min_le_right _ _) (e2.trans e1) (sq_nonneg _) (by positivity))
  refine ⟨A.pos (by linarith), e0, q1, by rw [A.deg]; linarith, by rw [A.deg]; linarith, A.eta k,
      by linarith, ?_,
    by simpa only [one_mul] using B⟩
  calc t*η k ≤ t*(1/(2*t)*1) := mul_le_mul_of_nonneg_left h3 ht.le
    _ = 1/2 := by field_simp

lemma eta_div : Tendsto (fun k => η k/ε k) atTop (𝓝 0) := by
  have := A.eta_lim.mul A.eps_lim
  rw [mul_zero] at this
  refine this.congr fun k => ?_
  have := (A.eps k).ne'
  field_simp

include ht conv

omit ht in
omit A in
lemma lim_a {s : ℝ} (hs : 0 < s) : Tendsto (fun k => (ε k)⁻¹ * lap (μ k) ((p k).X (q k)) s) atTop
    (𝓝 (Al ρ s)) := by
  have c := conv _ _ (exp_test hs).1
  rw [Al]
  exact c.congr fun k => rfl

lemma lim_y {s : ℝ} (hs : 0 < s) :
    Tendsto (fun k => ey (μ k) ((p k).X (q k)) (d k) (η k) t s/ε k) atTop (𝓝 (Al ρ (s*t))) := by
  have st := mul_pos hs ht
  have u := (A.eta_div.const_mul (s*t)).add
      (A.d_lim.mul (A.lap_shift st (by simpa using A.d_lim.inv₀ one_ne_zero)
    (lim_a conv st)))
  rw [mul_zero, one_mul, zero_add] at u
  refine u.congr fun k => ?_
  rw [ey, div_eq_inv_mul (s*t)]
  ring

lemma lim_z {s : ℝ} (hs : 0 < s) :
    Tendsto (fun k => ez (μ k) ((p k).X (q k)) (d k) (q k) (η k) t s/ε k) atTop (𝓝 (Al ρ (s/t))) := by
  have st := div_pos hs ht
  have l1 : Tendsto (fun k => (q k * d k)⁻¹) atTop (𝓝 1) := by
      simpa using (A.q_lim.mul A.d_lim).inv₀ (by norm_num)
  have u := (((A.q_lim.inv₀ one_ne_zero).mul A.eta_div).const_mul (s/t)).add (A.d_lim.mul (A.lap_shift st l1
    (lim_a conv st)))
  rw [mul_zero, mul_zero, one_mul, zero_add] at u
  refine u.congr fun k => ?_
  rw [ez, show s/(t*q k)/d k = (q k * d k)⁻¹ * (s/t) by rw [div_div, mul_assoc, ← div_div, div_eq_inv_mul]]
  ring

omit ht in
lemma lim_f {s : ℝ} (hs : 0 < s) : Tendsto (fun k => (ε k)⁻¹ * phi (μ k) ((p k).X (q k)) s) atTop
    (𝓝 (Be ρ s)) := by
  refine (conv _ _ (Pt_test hs)).congr' ?_
  filter_upwards [A.q_lim.eventually (lt_mem_nhds one_pos)] with k hk
  exact congrArg _ (integral_congr_ae ((A.pos hk).mono fun i hi => ite_eq_right hi.ne'))

lemma lim_1 (hx : 0 < x) : Tendsto (fun k => ∫ s, (ε k)⁻¹ * phi (μ k) ((p k).X (q k)) (s*t) *
    ((Real.exp (ey (μ k) ((p k).X (q k)) (d k) (η k) t s) - 1)/ε k) ∂expo) atTop (𝓝 (∫ s,
        Be ρ (s*t) * Al ρ (s*t) ∂expo)) := by
  have B := A.good hx ht
  refine tendsto_integral_filter_of_dominated_convergence (dom1 (2*(4*x+1)) t)
      (.of_forall fun k => ?_) ?_ dom1_int ?_
  · have := A.prob k
    exact ((((phi_meas (A.meas k)).comp (measurable_id.mul_const t)).const_mul _).mul
      (((ey_meas (A.meas k)).exp.sub_const 1).div_const _)).aestronglyMeasurable
  · filter_upwards [B] with k ⟨h, G⟩
    have := A.prob k
    exact expo_pos.mono fun s hs => (y_bounds (A.meas k) h G ht hs (by positivity)).2.2
  · filter_upwards [expo_pos] with s hs
    have m : ∀ᶠ k in atTop, max 0 (ey (μ k) ((p k).X (q k)) (d k) (η k) t s) = ey (μ k) ((p k).X (q k))
        (d k) (η k) t s := by
      filter_upwards [B] with k ⟨h, G⟩
      have := A.prob k
      exact max_eq_right (y_bounds (A.meas k) h G ht hs (by positivity)).1
    have E := exp_lim (y := fun k => max 0 (ey (μ k) ((p k).X (q k)) (d k) (η k) t s)) A.eps A.eps_lim
        (fun k => le_max_left _ _) ((A.lim_y ht conv hs).congr' (m.mono fun k hk => by simp only [hk]))
    exact (A.lim_f conv (mul_pos hs ht)).mul (E.1.congr' (m.mono fun k hk => by simp only [hk]))

lemma lim_2 (hx : 0 < x) : Tendsto (fun k => ∫ s,
    (Real.exp (-(ez (μ k) ((p k).X (q k)) (d k) (q k) (η k) t s)) - 1 +
    ez (μ k) ((p k).X (q k)) (d k) (q k) (η k) t s)/(ε k)^2 ∂expo) atTop (𝓝 (∫ s, Al ρ (s/t)^2/2 ∂expo)) := by
  have B := A.good hx ht
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s => 6*(2/t)^2*s^2 + 6*(2*(4*x+1))^2 + 24*(2/t)*s) (.of_forall fun k => ?_) ?_ ?_ ?_
  · have := A.prob k
    have m := ez_meas (d := d k) (q := q k) (η := η k) (t := t) (A.meas k)
    exact (((m.neg.exp.sub_const 1).add m).div_const _).aestronglyMeasurable
  · filter_upwards [B] with k ⟨h, G⟩
    have := A.prob k
    exact expo_pos.mono fun s hs => z_quad h G ht hs
  · have S1 := (expo_pow 1).1
    have S2 := (expo_pow 2).1
    simp only [pow_one] at S1
    exact ((S2.const_mul _).add (integrable_const _)).add (S1.const_mul _)
  · filter_upwards [expo_pos] with s hs
    have m : ∀ᶠ k in atTop, max 0 (ez (μ k) ((p k).X (q k)) (d k) (q k) (η k) t s) =
        ez (μ k) ((p k).X (q k)) (d k) (q k) (η k) t s := by
      filter_upwards [B] with k ⟨h, G⟩
      have := A.prob k
      exact max_eq_right (z_bounds h G ht hs).1
    have E := exp_lim (y := fun k => max 0 (ez (μ k) ((p k).X (q k)) (d k) (q k) (η k) t s)) A.eps A.eps_lim
        (fun k => le_max_left _ _) ((A.lim_z ht conv hs).congr' (m.mono fun k hk => by simp only [hk]))
    exact E.2.congr' (m.mono fun k hk => by simp only [hk])

/-- **The limit equation.** -/
theorem limit_equation (hx : 0 < x) : ∫ y, lift (Rt t) 1 y ∂ρ + (x-1) * ∫ y, lift (Dt t) 0 y ∂ρ =
    ∫ s, Be ρ (s*t) * Al ρ (s*t) ∂expo + ∫ s, Al ρ (s/t)^2/2 ∂expo := by
  have F := (A.first_order ht conv).add (((A.q_lim.inv₀ one_ne_zero).mul A.eta_lim).const_mul t⁻¹)
  rw [mul_zero, mul_zero, add_zero] at F
  refine tendsto_nhds_unique (F.congr' ?_) ((A.lim_1 ht conv hx).add (A.lim_2 ht conv hx))
  filter_upwards [A.good hx ht] with k ⟨h, G⟩
  have := A.prob k
  exact (identity (A.law k) h G ht (by positivity)).symm

end Approach
end SparseLaw.Slightly
