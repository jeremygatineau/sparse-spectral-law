module

public import SparseLaw.Slightly.Approach
public import SparseLaw.Slightly.Tests
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The first order terms of the closed equation

The mean of exp(-S t/X) over an exponential variable S is X/(X+t) (`expo_phi`). A change of t by a factor 1
+ O(ε) changes E[X/(X+t)] by O(ε²), and the coefficient is a mean of t X/(X+t)². This gives the limit of the
first order terms, divided by ε² (`first_order`). -/
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace SparseLaw.Slightly
open Stationary

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} {p : ∀ k, Inputs (Ω k)}
  {d : ℕ → ℝ≥0} {q ε η : ℕ → ℝ} {x t : ℝ}

/-- Powers of S times exp(S/2) are integrable. -/
lemma expo_half {k : ℝ} (hk : -1 < k) : Integrable (fun s => s^k * Real.exp (s/2)) expo := by
  refine expo_integrable.2
      ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (b := 1/2) hk one_pos (by norm_num)).congr
    (.of_forall fun s => ?_))
  simp only [Real.rpow_one]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

section one
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
  (mX : AEMeasurable X μ) (hX : ∀ᵐ i ∂μ, 0 < X i)
include mX hX

lemma phi_int (ht : 0 ≤ t) : Integrable (fun i => Real.exp (-(t/X i))) μ := by
  refine .of_bound (aemeasurable_const.div mX).neg.exp.aestronglyMeasurable 1 (hX.mono fun i hi => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
  positivity

lemma phi_le_one (ht : 0 ≤ t) : 0 ≤ phi μ X t ∧ phi μ X t ≤ 1 := by
  refine ⟨integral_nonneg fun i => (Real.exp_pos _).le, ?_⟩
  refine (integral_mono_ae (phi_int mX hX ht) (integrable_const 1) (hX.mono fun i hi => ?_)).trans (by simp)
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

lemma expo_phi (ht : 0 < t) : ∫ s, phi μ X (s*t) ∂expo = sti μ X t := by
  have m : AEMeasurable (fun i => t/X i) μ := aemeasurable_const.div mX
  have F := expo_fubini m (hX.mono fun i hi => by have : 0 < X i := hi; positivity)
  have e : ∫ i, 1/(1 + t/X i) ∂μ = sti μ X t :=
    integral_congr_ae (hX.mono fun i hi => by have : 0 < X i := hi; field_simp)
  rw [← e, ← F]
  simp only [phi, mul_div_assoc]

/-- The transforms φ and a are comparable. -/
lemma phi_le_lap (ht : 0 < t) : phi μ X t ≤ lap μ X (1/t) := by
  refine integral_mono_ae (phi_int mX hX ht.le) (lap_int mX (hX.mono fun _ h => h.le) (by positivity))
      (hX.mono fun i hi => ?_)
  have b {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ 1/(u+1) := by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp u)
  have b1 := b (div_pos ht hi)
  have b2 := b (div_pos hi ht)
  have e : 1/(t/X i+1) = 1 - 1/(X i/t+1) := by field_simp; ring
  change _ ≤ 1 - Real.exp (-(1/t*X i))
  rw [one_div_mul_eq_div]
  linarith

end one

namespace Approach
variable (A : Approach μ p d q ε η x)
include A

lemma pos {k : ℕ} (hq : 0 < q k) : ∀ᵐ i ∂μ k, 0 < (p k).X (q k) i := by
  filter_upwards [(A.law k).positive (A.eta k)] with i ⟨u, v⟩
  simp only [Inputs.X]
  positivity

/-- A factor 1 + o(1) in the argument of the transform a does not matter. -/
lemma lap_shift {φ : ℕ → ℝ} {l s : ℝ} (hs : 0 < s) (hφ : Tendsto φ atTop (𝓝 1))
    (h : Tendsto (fun k => (ε k)⁻¹ * lap (μ k) ((p k).X (q k)) s) atTop (𝓝 l)) :
    Tendsto (fun k => (ε k)⁻¹ * lap (μ k) ((p k).X (q k)) (φ k * s)) atTop (𝓝 l) := by
  have m1 : Tendsto (fun k => max 1 (φ k)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).max hφ
  have m2 : Tendsto (fun k => (max 1 (φ k)⁻¹)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).max (hφ.inv₀ one_ne_zero)).inv₀ (by simp)
  have u := m1.mul h
  have v := m2.mul h
  rw [one_mul] at u v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' v u ?_ ?_
  · filter_upwards [hφ.eventually (lt_mem_nhds one_pos)] with k hk
    have := A.prob k
    have L := lap_scale (A.meas k) (A.nonneg k) (s := φ k * s) (by positivity) (k := (φ k)⁻¹) (by positivity)
    rw [inv_mul_cancel_left₀ hk.ne'] at L
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 (A.eps k)).le
    rw [inv_mul_le_iff₀ (by positivity)]
    exact L
  · filter_upwards [hφ.eventually (lt_mem_nhds one_pos)] with k hk
    have := A.prob k
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (lap_scale (A.meas k) (A.nonneg k) hs.le hk.le) (inv_pos.2 (A.eps k)).le

/-- The first order terms: d E[X/(X + t q d)] - E[X/(X + t)] to order ε². -/
lemma first_order {ρ : Measure ℝ≥0∞} (ht : 0 < t)
    (conv : ∀ f l, Test f l → Tendsto (fun k => (ε k)⁻¹ * ∫ i, f ((p k).X (q k) i) ∂μ k) atTop (𝓝 (∫ y,
        lift f l y ∂ρ))) :
    Tendsto (fun k => ((d k:ℝ) * sti (μ k) ((p k).X (q k)) (t*q k*d k) -
        sti (μ k) ((p k).X (q k)) t)/(ε k)^2) atTop
      (𝓝 (∫ y, lift (Rt t) 1 y ∂ρ + (x-1) * ∫ y, lift (Dt t) 0 y ∂ρ)) := by
  have r := conv _ _ (Rt_test ht)
  have D := conv _ _ (Dt_test ht)
  let l : ℕ → ℝ := fun k => q k * d k
  have ll : Tendsto l atTop (𝓝 1) := by simpa using A.q_lim.mul A.d_lim
  have κ : Tendsto (fun k => (l k - 1)/ε k) atTop (𝓝 (1-x)) := by
    have := A.q_lim.sub A.rad
    refine this.congr fun k => ?_
    have := (A.eps k).ne'
    simp only [l, A.deg]
    field_simp
    ring
  -- the error of a change of t by a factor l
  let e : ℕ → ℝ := fun k => 2*|l k - 1| * ((ε k)⁻¹ * ∫ i, Rt t ((p k).X (q k) i) ∂μ k)
  have e0 : Tendsto e atTop (𝓝 0) := by
    have := (((ll.sub_const 1).abs.const_mul 2).mul r)
    simpa using this
  have cmp {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {c : ℝ} (hg : Test g c) (G : Tendsto (fun k => (ε k)⁻¹ * ∫ i,
      g ((p k).X (q k) i) ∂μ k) atTop (𝓝 (∫ y, lift g c y ∂ρ)))
      (i1 : ∀ᶠ k in atTop, Integrable (fun i => f k ((p k).X (q k) i)) (μ k))
      (i2 : ∀ k, Integrable (fun i => g ((p k).X (q k) i)) (μ k))
      (h : ∀ᶠ k in atTop, ∀ y, 0 ≤ y → |f k y - g y| ≤ 2*|l k - 1| * Rt t y) :
      Tendsto (fun k => (ε k)⁻¹ * ∫ i, f k ((p k).X (q k) i) ∂μ k) atTop (𝓝 (∫ y, lift g c y ∂ρ)) := by
    have z : Tendsto (fun k => (ε k)⁻¹ * ∫ i, f k ((p k).X (q k) i) ∂μ k - (ε k)⁻¹ * ∫ i,
        g ((p k).X (q k) i) ∂μ k) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ e0
      filter_upwards [i1, h] with k i1 h
      have := A.prob k
      rw [← mul_sub, ← integral_sub i1 (i2 k), norm_mul, Real.norm_of_nonneg (inv_pos.2 (A.eps k)).le]
      simp only [e]
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 (A.eps k)).le
      rw [← integral_const_mul]
      exact norm_integral_le_of_norm_le ((sti_int (A.meas k) (A.nonneg k) ht).const_mul _)
        ((A.nonneg k).mono fun i hi => h _ hi)
    simpa using z.add G
  have lh : ∀ᶠ k in atTop, 1/2 ≤ l k :=
    (ll.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1))).mono fun _ h => h.le
  have iR k {u : ℝ} (hu : 0 < u) : Integrable (fun i => Rt u ((p k).X (q k) i)) (μ k) := by
    have := A.prob k
    exact sti_int (A.meas k) (A.nonneg k) hu
  have near {k : ℕ} (hl : 1/2 ≤ l k) {y : ℝ} (hy : 0 ≤ y) : |t/(y+t*l k) - t/(y+t)| ≤ 2*|l k - 1| := by
    have : 0 < t*l k := by positivity
    have e : t/(y+t*l k) - t/(y+t) = -(l k - 1) * ((t/(y+t*l k)) * (t/(y+t))) := by field_simp; ring
    have a : t/(y+t*l k) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have b : t/(y+t) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    rw [e, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (t/(y+t*l k)) * (t/(y+t))), mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul a b (by positivity) (by norm_num)).trans (by norm_num))
        (abs_nonneg _)
  have r' := cmp (f := fun k => Rt (t*l k)) (Rt_test ht) r (lh.mono fun k hk => iR k (by positivity))
      (fun k => iR k ht)
    (lh.mono fun k hk y hy => by
      have : 0 < t*l k := by positivity
      have e : Rt (t*l k) y - Rt t y = -((l k - 1) * (t/(y+t*l k))) * Rt t y := by
          simp only [Rt]; field_simp; ring
      have a : t/(y+t*l k) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
      have R0 : 0 ≤ Rt t y := by simp only [Rt]; positivity
      rw [e, abs_mul, abs_neg, abs_mul, abs_of_nonneg R0, abs_of_nonneg (by positivity : 0 ≤ t/(y+t*l k)),
          mul_comm 2]
      gcongr)
  have D' := cmp (f := fun k y => Rt t y * (t/(y+t*l k))) (Dt_test ht) D
    (lh.mono fun k hk => by
      have := A.prob k
      have : 0 < t*l k := by positivity
      refine (iR k ht).mul_bdd (c := 2)
          (aemeasurable_const.div ((A.meas k).add_const _)).aestronglyMeasurable ?_
      filter_upwards [A.nonneg k] with i hi
      rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      nlinarith)
    (fun k => by
      have := A.prob k
      refine (iR k ht).mono' ?_ ((A.nonneg k).mono fun i hi => ?_)
      · exact ((by unfold Dt; fun_prop : Measurable (Dt t)).comp_aemeasurable (A.meas k)).aestronglyMeasurable
      · have R0 : 0 ≤ Rt t ((p k).X (q k) i) := by simp only [Rt]; positivity
        have R1 : Rt t ((p k).X (q k) i) ≤ 1 := by
            simp only [Rt]; exact div_le_one_of_le₀ (by linarith) (by positivity)
        rw [Dt_eq _ hi ht, Real.norm_of_nonneg (mul_nonneg R0 (by linarith))]
        nlinarith)
    (lh.mono fun k hk y hy => by
      have R0 : 0 ≤ Rt t y := by simp only [Rt]; positivity
      have e : Dt t y = Rt t y * (t/(y+t)) := by simp only [Dt, Rt]; field_simp
      rw [e, ← mul_sub, abs_mul, abs_of_nonneg R0, mul_comm]
      exact mul_le_mul_of_nonneg_right (near hk hy) R0)
  have T := r'.sub (κ.mul D')
  rw [show ∫ y, lift (Rt t) 1 y ∂ρ + (x-1) * ∫ y, lift (Dt t) 0 y ∂ρ =
    ∫ y, lift (Rt t) 1 y ∂ρ - (1-x) * ∫ y, lift (Dt t) 0 y ∂ρ by ring]
  refine T.congr' ?_
  filter_upwards [lh] with k hk
  have := A.prob k
  have tl : 0 < t*l k := by positivity
  have S : sti (μ k) ((p k).X (q k)) t - sti (μ k) ((p k).X (q k)) (t*q k*d k) =
      (l k - 1) * ∫ i, Rt t ((p k).X (q k) i) * (t/((p k).X (q k) i+t*l k)) ∂μ k := by
    rw [mul_assoc t, ← integral_const_mul]
    exact (integral_sub (iR k ht) (iR k tl)).symm.trans (integral_congr_ae ((A.nonneg k).mono fun i hi => by
      have : 0 ≤ (p k).X (q k) i := hi
      simp only [Rt]; field_simp; ring))
  have e0 := (A.eps k).ne'
  rw [A.deg k] at S ⊢
  have S' : (1+ε k) * sti (μ k) ((p k).X (q k)) (t*q k*(1+ε k)) - sti (μ k) ((p k).X (q k)) t =
      ε k * sti (μ k) ((p k).X (q k)) (t*q k*(1+ε k)) -
        (l k - 1) * ∫ i, Rt t ((p k).X (q k) i) * (t/((p k).X (q k) i+t*l k)) ∂μ k := by linarith
  rw [S', show ∫ i, Rt (t*l k) ((p k).X (q k) i) ∂μ k = sti (μ k) ((p k).X (q k)) (t*q k*(1+ε k)) by
    simp only [l, A.deg, sti, Rt, mul_assoc]]
  field_simp

end Approach
end SparseLaw.Slightly
