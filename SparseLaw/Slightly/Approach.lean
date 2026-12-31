module

public import SparseLaw.Slightly.Extract
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Approach to d = 1

Along a sequence, let d = 1 + ε, q = 1 - ε x (1 + o(1)) and η = o(ε²), with ε → 0 and x > 0. Then the bounds
for one message give the hypotheses of the compactness theorem, so ε⁻¹ Law(X) has a limit point ρ on (0,∞]
(`Approach.exists_limit`). They also give ε⁻¹ E[1 - exp(-s X)] ≤ K (1 + √s) for all s (`Approach.bounds`),
which is used to pass to the limit under an exponential integral. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace SparseLaw.Slightly
open Stationary

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} {p : ∀ k, Inputs (Ω k)}
  {d : ℕ → ℝ≥0} {q ε η : ℕ → ℝ} {x : ℝ}

/-- Stationary laws at d = 1 + ε, q = 1 - ε x and η = o(ε²), with ε → 0. -/
structure Approach (μ : ∀ k, Measure (Ω k)) (p : ∀ k, Inputs (Ω k)) (d : ℕ → ℝ≥0) (q ε η : ℕ → ℝ)
    (x : ℝ) : Prop where
  prob : ∀ k, IsProbabilityMeasure (μ k)
  law : ∀ k, Law (μ k) (d k) (q k) (η k) (p k)
  eps : ∀ k, 0 < ε k
  eps_lim : Tendsto ε atTop (𝓝 0)
  deg : ∀ k, (d k : ℝ) = 1 + ε k
  rad : Tendsto (fun k => (1 - q k)/ε k) atTop (𝓝 x)
  eta : ∀ k, 0 < η k
  eta_lim : Tendsto (fun k => η k/(ε k)^2) atTop (𝓝 0)

namespace Approach
variable (A : Approach μ p d q ε η x)
include A

lemma comp {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Approach (fun k => μ (φ k)) (fun k => p (φ k)) (d ∘ φ) (q ∘ φ) (ε ∘ φ) (η ∘ φ) x where
  prob _ := A.prob _
  law _ := A.law _
  eps _ := A.eps _
  eps_lim := A.eps_lim.comp hφ
  deg _ := A.deg _
  rad := A.rad.comp hφ
  eta _ := A.eta _
  eta_lim := A.eta_lim.comp hφ

lemma nonneg (k : ℕ) : ∀ᵐ i ∂μ k, 0 ≤ (p k).X (q k) i := (A.law k).nonneg

lemma meas (k : ℕ) : AEMeasurable ((p k).X (q k)) (μ k) := ((A.law k).children 0).aemeasurable_snd

lemma q_lim : Tendsto q atTop (𝓝 1) := by
  have : Tendsto (fun k => 1 - (1 - q k)/ε k * ε k) atTop (𝓝 (1 - x*0)) := (A.rad.mul A.eps_lim).const_sub 1
  rw [mul_zero, sub_zero] at this
  refine this.congr fun k => ?_
  have := (A.eps k).ne'
  field_simp
  ring

lemma d_lim : Tendsto (fun k => (d k : ℝ)) atTop (𝓝 1) := by
  simp_rw [A.deg]
  simpa using A.eps_lim.const_add 1

/-- The elementary inequalities that hold for large k. -/
lemma small {e : ℝ} (he : 0 < e) (hx : 0 < x) : ∀ᶠ k in atTop, ε k ≤ 1 ∧ 1/2 ≤ q k ∧ q k < 1 ∧ η k ≤
    e * (ε k)^2 ∧
    max (d k : ℝ) (1/q k) - 1 ≤ (4*x+1) * ε k ∧ x/2 * ε k ≤ 1/q k - 1 := by
  filter_upwards [A.eps_lim.eventually (gt_mem_nhds one_pos),
      A.q_lim.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1)),
    A.rad.eventually (lt_mem_nhds (half_lt_self hx)), A.rad.eventually (gt_mem_nhds (by linarith : x < 2*x)),
    A.eta_lim.eventually (gt_mem_nhds he)] with k e1 q1 x1 x2 h1
  have e0 := A.eps k
  rw [lt_div_iff₀ e0] at x1
  rw [div_lt_iff₀ e0] at x2
  rw [div_lt_iff₀ (by positivity)] at h1
  have q0 : 0 < q k := by linarith
  have := mul_pos hx e0
  have Q : 1/q k - 1 = (1 - q k)/q k := by field_simp
  refine ⟨e1.le, q1.le, by nlinarith, h1.le, ?_, ?_⟩
  · rw [sub_le_iff_le_add]
    refine max_le ?_ ?_
    · rw [A.deg]; nlinarith
    · rw [← sub_le_iff_le_add, Q, div_le_iff₀ q0]; nlinarith
  · rw [Q, le_div_iff₀ q0]; nlinarith

/-- The bound for all s. The square root comes from the regularization. -/
theorem bounds (hx : 0 < x) {e : ℝ} (he : 0 < e) : ∀ᶠ k in atTop, ∀ s, 0 ≤ s →
    (ε k)⁻¹ * lap (μ k) ((p k).X (q k)) s ≤ 2*(4*x+1) + 2*√(e*s) := by
  filter_upwards [A.small (e := e/2) (by positivity) hx] with k ⟨e1, q1, q2, h1, m, _⟩ s hs
  have := A.prob k
  have e0 := A.eps k
  have q0 : 0 < q k := by linarith
  have d0 : 0 < (d k : ℝ) := by rw [A.deg]; linarith
  have U := lap_upper (A.law k) d0 q0 (A.eta k) hs
  set a := lap (μ k) ((p k).X (q k)) s
  have a0 : 0 ≤ a := lap_nonneg (A.nonneg k) hs
  obtain ⟨b, hb⟩ : ∃ b, a = ε k * b := ⟨a/ε k, by field_simp⟩
  have b0 : 0 ≤ b := by rw [hb] at a0; exact nonneg_of_mul_nonneg_right a0 e0
  rw [hb, inv_mul_cancel_left₀ e0.ne']
  have r0 := Real.sqrt_nonneg (e*s)
  have r1 := Real.sq_sqrt (show 0 ≤ e*s by positivity)
  have T : s/q k * η k ≤ e*s*(ε k)^2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ q0]
    have := mul_le_mul_of_nonneg_left h1 hs
    have : 0 ≤ e*s*(ε k)^2 := by positivity
    nlinarith
  have M : max (d k : ℝ) (1/q k) * a ≤ a + (4*x+1)*ε k*a := by nlinarith
  rw [hb] at U M
  have F : (ε k)^2 * (b^2/2) ≤ (ε k)^2 * (√(e*s)^2 + (4*x+1)*b) := by rw [r1]; nlinarith
  have F := le_of_mul_le_mul_left F (by positivity)
  by_contra! c
  nlinarith [mul_nonneg b0 r0, mul_nonneg b0 hx.le, mul_nonneg r0 hx.le]

/-- Limit points of ε⁻¹ Law(X). -/
theorem exists_limit (hx : 0 < x) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ : Measure ℝ≥0∞, IsFiniteMeasure ρ ∧ ρ
    {0} = 0 ∧
    0 < ∫ y, W y ∂ρ ∧ ∀ f l, Test f l → Tendsto (fun k => (ε (φ k))⁻¹ * ∫ i,
        f ((p (φ k)).X (q (φ k)) i) ∂μ (φ k)) atTop
      (𝓝 (∫ y, lift f l y ∂ρ)) := by
  have g0 : 0 < min 1 (x/2) := by positivity
  have lo : ∀ᶠ k in atTop, min 1 (x/2)/120 ≤ (ε k)⁻¹ * ∫ i, wt ((p k).X (q k) i) ∂μ k := by
    filter_upwards [A.small (e := min 1 (x/2)/480) (by positivity) hx] with k ⟨e1, q1, q2, h1, _, l⟩
    have := A.prob k
    have e0 := A.eps k
    have L := mass_lower (A.law k) (by rw [A.deg]; linarith) (by rw [A.deg]; linarith) q1 q2.le (A.eta k)
        (g := min 1 (x/2) * ε k)
      (by rw [A.deg]; nlinarith [min_le_left 1 (x/2)]) (by nlinarith [min_le_right 1 (x/2)])
          (by nlinarith [mul_pos g0 e0])
    rw [← div_eq_inv_mul, le_div_iff₀ e0]
    refine le_of_eq_of_le (by ring) L
  obtain ⟨N, hN⟩ := eventually_atTop.1 lo
  have sh : Tendsto (fun k => k + N) atTop atTop := tendsto_add_atTop_nat N
  have B := A.comp sh
  have pr := A.prob
  obtain ⟨φ, hφ, ρ, r0, r1, r2, r3⟩ := extract (μ := fun k => μ (k+N)) (X := fun k => (p (k+N)).X (q (k+N)))
      (ε := fun k => ε (k+N))
    (C := 2*(4*x+1)+2) (c := min 1 (x/2)/120) (fun k => A.meas _) (fun k => A.nonneg _) (fun k => A.eps _)
        (by positivity)
    (fun k => hN _ (Nat.le_add_left _ _)) fun s hs => by
      refine sh.eventually (p := fun k => (ε k)⁻¹ * ∫ i, one_sub_exp s ((p k).X (q k) i) ∂μ k ≤ _) ?_
      filter_upwards [A.bounds hx (e := 1/s) (by positivity)] with k hk
      refine (hk s hs.le).trans (add_le_add le_rfl ?_)
      rw [one_div_mul_cancel hs.ne', Real.sqrt_one, mul_one]
  exact ⟨fun k => φ k + N, fun a b h => Nat.add_lt_add_right (hφ h) N, ρ,
      ⟨r1.trans_lt ENNReal.ofReal_lt_top⟩, r0,
    (by positivity : (0:ℝ) < min 1 (x/2)/120).trans_le r2, r3⟩

end SparseLaw.Slightly.Approach
