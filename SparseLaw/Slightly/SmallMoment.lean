module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import SparseLaw.Slightly.Degenerate
public import SparseLaw.Slightly.Moments
public import SparseLaw.Slightly.Palm
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.Independence.Integration

@[expose] public section


/-! # A uniform small moment

Along an approach to d = 1 with η^γ ≤ ε² the moment E X^γ is at most C ε, for each small γ > 0
(`Limit.moment`). Fix a small δ. If U < δ use X ≤ V/q. If U ≥ δ use X ≤ 1/δ, and X ≤ y/q if also V ≤ y. The
inputs are independent, so

  E X^γ ≤ P(U < δ) q^(-γ) E V^γ + P(U ≥ δ) ((y/q)^γ + δ^(-γ) P(V > y)).

Here E V^γ ≤ η^γ + d E X^γ. The limit law has mass 2 on (0,∞), so P(U ≥ δ) is close to 2 ε, and the factor
of E X^γ is at most 1 - 0.3 ε. The other terms are of order ε² if y^γ = ε. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace SparseLaw.Slightly
open Stationary

section one
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℝ≥0} {q η : ℝ}
    {p : Inputs Ω}

/-- The tail of a nonnegative variable. -/
lemma tail_le {Y : Ω → ℝ} (mY : AEMeasurable Y μ) (hY : ∀ᵐ i ∂μ, 0 ≤ Y i) {y : ℝ} (hy : 0 < y) :
    ∫ i, (Ici y).indicator (fun _ => (1:ℝ)) (Y i) ∂μ ≤ 2 * lap μ Y (1/y) := by
  have m : Measurable ((Ici y).indicator fun _ : ℝ => (1:ℝ)) := measurable_const.indicator measurableSet_Ici
  rw [lap, ← integral_const_mul]
  refine integral_mono_ae (.of_bound (m.comp_aemeasurable mY).aestronglyMeasurable 1 (.of_forall fun i => ?_))
    ((lap_int mY hY (by positivity)).const_mul 2) (hY.mono fun i hi => ?_)
  · simp only [indicator]; split_ifs <;> simp
  · simp only [indicator, mem_Ici]
    split_ifs with h
    · have a : Real.exp (-(1/y*Y i)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by
        rw [neg_le_neg_iff, one_div_mul_eq_div, le_div_iff₀ hy]; linarith)
      have b : Real.exp (-1) < 1/2 := by
        have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
        rw [Real.exp_neg, ← one_div]
        exact one_div_lt_one_div_of_lt two_pos (by linarith)
      linarith
    · have := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity : 0 ≤ 1/y*Y i))
      linarith

/-- The moment in terms of the inputs. -/
lemma moment_step (h : Law μ d q η p) (hd : 1 ≤ (d:ℝ)) (hq : 0 < q) (he : 0 < η) {γ δ y : ℝ} (h0 : 0 < γ)
    (h1 : γ ≤ 1) (hδ : 0 < δ) (hy : 0 < y) :
    Integrable (fun i => p.X q i^γ) μ ∧ ∫ i, p.X q i^γ ∂μ ≤
      (1 - ∫ i, (Ici δ).indicator (fun _ => (1:ℝ)) (p.V i) ∂μ) * ((1/q)^γ * (η^γ + d * ∫ i, p.X q i^γ ∂μ)) +
      (∫ i, (Ici δ).indicator (fun _ => (1:ℝ)) (p.V i) ∂μ) * ((y/q)^γ + (1/δ)^γ * ∫ i,
          (Ici y).indicator (fun _ => (1:ℝ)) (p.V i) ∂μ) := by
  have mX := (h.children 0).aemeasurable_snd
  have mU := h.copies.aemeasurable_fst
  have mV := h.copies.aemeasurable_snd
  have P := h.positive he
  have iX : Integrable (fun i => p.X q i^γ) μ := by
    refine .of_bound (mX.pow_const γ).aestronglyMeasurable ((1/η)^γ) ?_
    filter_upwards [h.nonneg, h.bounded hq he] with i a b
    rw [Real.norm_of_nonneg (Real.rpow_nonneg a _)]
    exact Real.rpow_le_rpow a b h0.le
  obtain ⟨iV, bV⟩ := rpow_input h (by linarith) he h0 h1 hd iX
  refine ⟨iX, ?_⟩
  let J : ℝ → ℝ → ℝ := fun y => (Ici y).indicator fun _ => (1:ℝ)
  have mJ y : Measurable (J y) := measurable_const.indicator measurableSet_Ici
  have J0 y v : 0 ≤ J y v ∧ J y v ≤ 1 := by simp only [J, indicator]; split_ifs <;> simp
  have iJ y {Y : Ω → ℝ} (mY : AEMeasurable Y μ) : Integrable (fun i => J y (Y i)) μ :=
    .of_bound ((mJ y).comp_aemeasurable mY).aestronglyMeasurable 1 (.of_forall fun i => by
      rw [Real.norm_of_nonneg (J0 _ _).1]; exact (J0 _ _).2)
  have a1 : Integrable (fun i => 1 - J δ (p.U i)) μ := (integrable_const 1).sub (iJ δ mU)
  have a2 : Integrable (fun i => (1/q)^γ * p.V i^γ) μ := iV.const_mul _
  have a3 : Integrable (fun i => (y/q)^γ + (1/δ)^γ * J y (p.V i)) μ :=
      (integrable_const _).add ((iJ y mV).const_mul _)
  have I1 : IndepFun (fun i => 1 - J δ (p.U i)) (fun i => (1/q)^γ * p.V i^γ) μ :=
    h.independent.comp (φ := fun u => 1 - J δ u) (ψ := fun v => (1/q)^γ * v^γ) (measurable_const.sub (mJ δ))
        (by fun_prop)
  have I2 : IndepFun (fun i => J δ (p.U i)) (fun i => (y/q)^γ + (1/δ)^γ * J y (p.V i)) μ :=
    h.independent.comp (φ := J δ) (ψ := fun v => (y/q)^γ + (1/δ)^γ * J y v) (mJ δ)
        (((mJ y).const_mul _).const_add _)
  have eU : ∫ i, J δ (p.U i) ∂μ = ∫ i, J δ (p.V i) ∂μ := (h.copies.comp (u := J δ) (mJ δ)).integral_eq
  have E1 := I1.integral_fun_mul_eq_mul_integral a1.aestronglyMeasurable a2.aestronglyMeasurable
  have E2 := I2.integral_fun_mul_eq_mul_integral (iJ δ mU).aestronglyMeasurable a3.aestronglyMeasurable
  have b1 := I1.integrable_mul a1 a2
  have b2 := I2.integrable_mul (iJ δ mU) a3
  have M := integral_mono_ae iX (b1.add b2) (g := fun i => (1 - J δ (p.U i)) * ((1/q)^γ * p.V i^γ) +
      J δ (p.U i) * ((y/q)^γ + (1/δ)^γ * J y (p.V i))) (by
    filter_upwards [P, h.nonneg] with i ⟨u, v⟩ x0
    have x1 : p.X q i ≤ 1/q * p.V i := by
      rw [Inputs.X, one_div_mul_eq_div]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    by_cases hu : δ ≤ p.U i
    · rw [show J δ (p.U i) = 1 from indicator_of_mem (s := Ici δ) hu _, sub_self, zero_mul, zero_add, one_mul]
      by_cases hv : y ≤ p.V i
      · rw [show J y (p.V i) = 1 from indicator_of_mem (s := Ici y) hv _, mul_one]
        have : p.X q i ≤ 1/δ := by
          rw [Inputs.X, div_le_div_iff₀ (by positivity) hδ]
          nlinarith [mul_le_mul_of_nonneg_right hu v.le]
        exact (Real.rpow_le_rpow x0 this h0.le).trans (le_add_of_nonneg_left (by positivity))
      · rw [show J y (p.V i) = 0 from indicator_of_notMem (s := Ici y) hv _, mul_zero, add_zero]
        refine Real.rpow_le_rpow x0 (x1.trans ?_) h0.le
        rw [one_div_mul_eq_div]
        gcongr
        exact (not_le.1 hv).le
    · rw [show J δ (p.U i) = 0 from indicator_of_notMem (s := Ici δ) hu _, sub_zero, zero_mul, add_zero,
        one_mul,
        ← Real.mul_rpow (by positivity) v.le]
      exact Real.rpow_le_rpow x0 x1 h0.le)
  have s := integral_add b1 b2
  refine M.trans (s.le.trans ?_)
  have E1' : ∫ i, ((fun i => 1 - J δ (p.U i)) * fun i => (1/q)^γ * p.V i^γ) i ∂μ = _ := E1
  have E2' : ∫ i, ((fun i => J δ (p.U i)) * fun i => (y/q)^γ + (1/δ)^γ * J y (p.V i)) i ∂μ = _ := E2
  rw [E1', E2', integral_sub (integrable_const _) (iJ δ mU), integral_const_mul,
      integral_add (integrable_const _) ((iJ y mV).const_mul _),
    integral_const_mul, eU]
  simp only [integral_const, probReal_univ, one_smul]
  have : ∫ i, J δ (p.V i) ∂μ ≤ 1 := (integral_mono (iJ δ mV) (integrable_const 1) fun i => (J0 _ _).2).trans
      (by simp)
  have Q : 0 ≤ (1/q)^γ := by positivity
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bV Q) (sub_nonneg.2 this)) le_rfl

end one

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} {p : ∀ k, Inputs (Ω k)}
  {d : ℕ → ℝ≥0} {q ε η : ℕ → ℝ} {c x : ℝ} {ρ ν : Measure ℝ≥0∞}

/-- About 2ε inputs are not small. -/
lemma Limit.many (A : Approach μ p d q ε η x) (L : Limit μ (fun k => (p k).X (q k)) ε ρ)
    (hρ : ρ = ENNReal.ofReal 2 • ν)
    (F : Fixed c ν) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, 1.5 * ε k ≤ ∫ i, (Ici δ).indicator (fun _ => (1:ℝ))
        ((p k).V i) ∂μ k := by
  have := F.prob
  obtain ⟨δ', p0, p1, hδ⟩ := F.small (e := ENNReal.ofReal (1/10)) (by simp)
  have q0 := ENNReal.toReal_pos p0.ne' p1
  set a := δ'.toReal
  let g : ℝ → ℝ := fun x => min 1 (max 0 (x/(a/2) - 1))
  have gc : Continuous g := by fun_prop
  have T : Test g 1 := by
    refine ⟨gc.continuousOn, ?_, 0, ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop a] with x hx
      have : 1 ≤ x/(a/2) - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; linarith
      exact (min_eq_left (this.trans (le_max_right _ _))).symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < a/2)] with x hx
      have : x/(a/2) - 1 ≤ 0 := by rw [sub_nonpos, div_le_one (by positivity)]; exact hx.2.le
      simp only [g]
      rw [max_eq_left this, min_eq_right zero_le_one, zero_div]
  have g1 x : 0 ≤ g x ∧ g x ≤ 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have low : (1.8:ℝ) ≤ ∫ y, lift g 1 y ∂ρ := by
    have cl : Continuous (lift g 1) := lift_cont T.cont T.top
    have b (y : ℝ≥0∞) : 0 ≤ lift g 1 y ∧ lift g 1 y ≤ 1 := by
      by_cases h : y = ∞
      · simp [h]
      · rw [lift_of _ _ h]; exact g1 _
    have i : Integrable (lift g 1) ν := .of_bound cl.aestronglyMeasurable 1 (.of_forall fun y => by
      rw [Real.norm_of_nonneg (b y).1]; exact (b y).2)
    have m : ν.real (Ici δ') ≤ ∫ y, lift g 1 y ∂ν := by
      rw [← integral_indicator_one measurableSet_Ici]
      refine integral_mono ((integrable_const 1).indicator measurableSet_Ici) i fun y => ?_
      by_cases h : y ∈ Ici δ'
      · rw [indicator_of_mem h]
        by_cases t : y = ∞
        · simp [t]
        rw [lift_of _ _ t]
        have : a ≤ y.toReal := ENNReal.toReal_mono t h
        have : 1 ≤ y.toReal/(a/2) - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; linarith
        exact (min_eq_left (this.trans (le_max_right _ _))).ge
      · rw [indicator_of_notMem h]; exact (b y).1
    have n : ν.real (Ici δ') = 1 - ν.real (Iio δ') := by
        rw [← compl_Iio, measureReal_compl measurableSet_Iio]; simp
    have n' : ν.real (Iio δ') ≤ 1/10 := ENNReal.toReal_le_of_le_ofReal (by norm_num) hδ
    rw [hρ, integral_smul_measure, ENNReal.toReal_ofReal two_pos.le, smul_eq_mul]
    linarith
  refine ⟨a/4, by positivity, ?_⟩
  filter_upwards [(L.conv g 1 T).eventually (lt_mem_nhds (by linarith : (1.5:ℝ) < _)),
      A.q_lim.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1)),
    A.q_lim.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with k hk q1 q2
  have := A.prob k
  have e0 := A.eps k
  have mV := (A.law k).copies.aemeasurable_snd
  have m : Measurable ((Ici (a/4)).indicator fun _ : ℝ => (1:ℝ)) :=
      measurable_const.indicator measurableSet_Ici
  rw [← div_eq_inv_mul, lt_div_iff₀ e0] at hk
  refine hk.le.trans (integral_mono_ae
    (.of_bound (gc.measurable.comp_aemeasurable (A.meas k)).aestronglyMeasurable 1
    (.of_forall fun i => by rw [Real.norm_of_nonneg (g1 _).1]; exact (g1 _).2))
    (.of_bound (m.comp_aemeasurable mV).aestronglyMeasurable 1 (.of_forall fun i => by
      simp only [indicator]; split_ifs <;> simp)) ?_)
  filter_upwards [(A.law k).positive (A.eta k), A.nonneg k] with i ⟨u, v⟩ x0
  by_cases h : a/4 ≤ (p k).V i
  · rw [indicator_of_mem (s := Ici (a/4)) h]; exact (g1 _).2
  · rw [indicator_of_notMem (s := Ici (a/4)) h]
    have q0 : 0 < q k := by linarith
    have : q k * (p k).X (q k) i ≤ (p k).V i := by
      rw [Inputs.X, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [mul_pos (mul_pos u v) v]
    have : (p k).X (q k) i/(a/2) - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one (by positivity)]
      nlinarith [not_le.1 h]
    simp only [g]
    rw [max_eq_left this, min_eq_right zero_le_one]

/-- The arithmetic of one step. -/
private lemma absorb_small {M e u g Q D A B : ℝ} (M0 : 0 ≤ M) (e0 : 0 < e) (e1 : e ≤ 1/10) (u1 : 1.5*e ≤ u)
    (u2 : u ≤ A*e)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ 1 + 0.1*e) (hg0 : 0 ≤ g) (hg : g ≤ e^2) (hD : D = 1 + e) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : M ≤ (1-u)*(Q*(g + D*M)) + u*(B*e)) : M ≤ 10*(2 + A*B)*e := by
  have a1 : (1-u)*(Q*(g + D*M)) ≤ 2*e^2 + (1 - 0.3*e)*M := by
    have b1 : (1-u)*Q ≤ (1-1.5*e)*(1+0.1*e) := mul_le_mul (by linarith) hQ hQ0 (by linarith)
    have b2 : (1-1.5*e)*(1+0.1*e) ≤ 1 := by nlinarith
    have b3 : (1-1.5*e)*(1+0.1*e)*(1+e) ≤ 1 - 0.3*e := by
        nlinarith [mul_pos e0 e0, mul_pos (mul_pos e0 e0) e0]
    have b4 : (1-u)*Q*g ≤ 1*e^2 := mul_le_mul (b1.trans b2) hg hg0 zero_le_one
    have b5 : (1-u)*Q*(1+e)*M ≤ (1 - 0.3*e)*M :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right b1 (by linarith)).trans b3) M0
    rw [hD]
    nlinarith
  have a2 : u*(B*e) ≤ A*e*(B*e) := mul_le_mul_of_nonneg_right u2 (by positivity)
  have a3 : e*(0.3*M) ≤ e*((2 + A*B)*e) := by nlinarith
  have := le_of_mul_le_mul_left a3 e0
  have : 0 ≤ (2 + A*B)*e := by positivity
  linarith

private lemma root_le {a e K : ℝ} (e0 : 0 < e) (K0 : 0 < K) (h : a + a^2/2 ≤ 2*e^2 + (a + K*e*a)) : a ≤
    (2*K+2)*e := by
  by_contra! hc
  have r2 : 2*e < a := by nlinarith [mul_pos K0 e0]
  have r1 : (2*K+2)*e*a < a*a := mul_lt_mul_of_pos_right hc (by linarith)
  have r3 : 2*e*e < a*e := mul_lt_mul_of_pos_right r2 e0
  nlinarith

/-- **A uniform small moment.** -/
theorem Limit.moment (A : Approach μ p d q ε η x) (hx : 0 < x) (L : Limit μ (fun k => (p k).X (q k)) ε ρ)
    (hρ : ρ = ENNReal.ofReal 2 • ν) (F : Fixed c ν) {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1/2)
        (hs : γ*(4*x+1) ≤ 1/10)
    (tiny : ∀ᶠ k in atTop, η k^γ ≤ (ε k)^2) :
    ∃ C, ∀ᶠ k in atTop, Integrable (fun i => (p k).X (q k) i^γ) (μ k) ∧ (ε k)⁻¹ * ∫ i, (p k).X
        (q k) i^γ ∂μ k ≤ C := by
  obtain ⟨δ, δ0, N⟩ := L.many A hρ F
  set K := 4*x+1 with hK
  have K0 : 0 < K := by positivity
  let U := 2*(1/δ + 2*(2*K + 2*√(1/δ)))
  let B := 2 + (1/δ)^γ*(8*K+10)
  refine ⟨10*(2 + U*B), ?_⟩
  filter_upwards [N, tiny, A.small (e := 1) one_pos hx, A.bounds hx one_pos,
      A.eps_lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10))]
    with k u1 t ⟨_, q1, q2, h2, m, _⟩ b e1
  have := A.prob k
  have e0 := A.eps k
  have n0 := A.eta k
  have l := A.law k
  have q0 : 0 < q k := by linarith
  have dd : (d k : ℝ) = 1 + ε k := A.deg k
  have d1 : 1 ≤ (d k : ℝ) := by rw [dd]; linarith
  have d0 : 0 < (d k : ℝ) := by linarith
  have mX := A.meas k
  have nX := A.nonneg k
  have mV := l.copies.aemeasurable_snd
  have nV : ∀ᵐ i ∂μ k, 0 ≤ (p k).V i := (l.positive n0).mono fun i h => h.2.le
  have q3 : 1/q k ≤ 2 := by rw [div_le_iff₀ q0]; linarith
  -- the cut y with y^γ = ε
  obtain ⟨y, hy⟩ : ∃ y, y = ε k^(1/γ) := ⟨_, rfl⟩
  have y0 : 0 < y := by rw [hy]; positivity
  have yγ : y^γ = ε k := by rw [hy, ← Real.rpow_mul e0.le, one_div_mul_cancel h0.ne', Real.rpow_one]
  have ye : y ≤ (ε k)^2 := by
    rw [hy, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge e0 (by linarith) ?_
    rw [le_div_iff₀ h0]; push_cast; linarith
  have ny : η k ≤ y^2 := by
    refine (Real.rpow_le_rpow_iff n0.le (by positivity) h0).1 (t.trans (le_of_eq ?_))
    rw [← yγ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul y0.le, ← Real.rpow_mul y0.le,
        mul_comm]
  have ny : η k/y ≤ (ε k)^2 := by rw [div_le_iff₀ y0]; nlinarith
  -- transforms of the input
  have iV {s : ℝ} (hs : 0 < s) : lap (μ k) (p k).V s ≤ s*η k + 2*lap (μ k) ((p k).X (q k)) s := by
    have a0 := lap_nonneg (μ := μ k) nX hs.le
    have a1 : lap (μ k) ((p k).X (q k)) (s/d k) ≤ lap (μ k) ((p k).X (q k)) s := by
      have := lap_scale mX nX hs.le (k := 1/d k) (by positivity)
      rwa [one_div_mul_eq_div, max_eq_left (by rw [div_le_one d0]; exact d1), one_mul] at this
    rw [lap_input l d0 n0 hs.le]
    have := Real.one_sub_le_exp_neg (s*η k + d k * lap (μ k) ((p k).X (q k)) (s/d k))
    have : (d k:ℝ) * lap (μ k) ((p k).X (q k)) (s/d k) ≤ 2 * lap (μ k) ((p k).X (q k)) s :=
      mul_le_mul (by rw [dd]; linarith) a1 (lap_nonneg nX (by positivity)) two_pos.le
    linarith
  -- the number of inputs above δ
  have u2 : ∫ i, (Ici δ).indicator (fun _ => (1:ℝ)) ((p k).V i) ∂μ k ≤ U*ε k := by
    have t1 := tail_le mV nV δ0
    have t2 := iV (by positivity : 0 < 1/δ)
    have t3 := b (1/δ) (by positivity)
    rw [← div_eq_inv_mul, div_le_iff₀ e0, one_mul] at t3
    have t4 : 1/δ*η k ≤ 1/δ*ε k := mul_le_mul_of_nonneg_left (h2.trans (by nlinarith)) (by positivity)
    simp only [U]
    linarith
  -- the number of inputs above y
  have w : ∫ i, (Ici y).indicator (fun _ => (1:ℝ)) ((p k).V i) ∂μ k ≤ (8*K+10)*ε k := by
    have t1 := tail_le mV nV y0
    have t2 := iV (by positivity : 0 < 1/y)
    have t3 := lap_upper l d0 q0 n0 (s := 1/y) (by positivity)
    have a0 := lap_nonneg (μ := μ k) nX (by positivity : 0 ≤ 1/y)
    rw [one_div_mul_eq_div] at t2
    set a := lap (μ k) ((p k).X (q k)) (1/y)
    have t4 : 1/y/q k*η k ≤ 2*(ε k)^2 := by
      rw [show 1/y/q k*η k = 1/q k*(η k/y) by ring]
      exact mul_le_mul q3 ny (by positivity) two_pos.le
    have t5 : max (d k:ℝ) (1/q k)*a ≤ (1 + K*ε k)*a := mul_le_mul_of_nonneg_right (by linarith only [m]) a0
    have a1 : a ≤ (2*K+2)*ε k := root_le e0 K0 (by linarith only [t3, t4, t5])
    have e2 : (ε k)^2 ≤ ε k := by rw [sq]; exact mul_le_of_le_one_left e0.le (by linarith only [e1])
    linarith only [t1, t2, a1, e2, ny]
  obtain ⟨iX, S⟩ := moment_step l d1 q0 n0 h0 (by linarith) δ0 y0
  refine ⟨iX, ?_⟩
  have M0 : 0 ≤ ∫ i, (p k).X (q k) i^γ ∂μ k :=
      integral_nonneg_of_ae (nX.mono fun i hi => Real.rpow_nonneg hi _)
  have Q : (1/q k)^γ ≤ 1 + 0.1*ε k := by
    have q4 : 0 < 1/q k := by positivity
    have r := rpow_one_add_le_one_add_mul_self (s := 1/q k - 1) (p := γ) (by linarith only [q4]) h0.le
        (by linarith only [h1])
    rw [add_sub_cancel] at r
    have : 1/q k - 1 ≤ K*ε k := by linarith [le_max_right (d k:ℝ) (1/q k)]
    have := mul_le_mul_of_nonneg_left this h0.le
    have := mul_le_mul_of_nonneg_right hs e0.le
    linarith only [r, this, mul_le_mul_of_nonneg_left ‹1/q k - 1 ≤ K*ε k› h0.le]
  have Y : (y/q k)^γ ≤ 2*ε k := by
    rw [div_eq_mul_one_div, Real.mul_rpow y0.le (by positivity), yγ]
    nlinarith
  have B0 : 0 ≤ B := by positivity
  have R := absorb_small M0 e0 e1.le u1 u2 (by positivity) Q (by positivity) t dd (by positivity) B0
    (S.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (c := B*ε k) (by
      have := mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ (1/δ)^γ)
      simp only [B]; linarith) (by nlinarith))))
  rwa [← div_eq_inv_mul, div_le_iff₀ e0]

end SparseLaw.Slightly
