module

public import SparseLaw.Slightly.FirstOrder
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The integrands of the closed equation

For one law, let a be the transform E[1 - exp(-s X)], φ(t) = E exp(-t/X), and

  y(s) = s t η + d a(s t/d),   z(s) = s η/(t q) + d a(s/(t q d)).

The closed equation is E[φ(S t) exp y(S)] = 1 - E exp(-z(S)). Here its terms are ordered by their size in ε
(`identity`), and both remainders are bounded by functions of s that are integrable for the exponential law
(`y_bounds`, `z_bounds`). -/
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace SparseLaw.Slightly
open Stationary

/-- The dominating function for the product term. -/
lemma dominate {K t s u v w : ℝ} (hK : 0 ≤ K) (ht : 0 < t) (hs : 0 < s) (hu : 0 ≤ u)
    (h1 : u ≤ K + 2*√(1/(s*t))) (h2 : v ≤ s*t + 2*(K + 2*√(s*t))) (h3 : w ≤ s/2 + 2) (v0 : 0 ≤ v) :
    u * (v * Real.exp w) ≤ (K+2/√t)*(t+2*K+4*√t)*Real.exp 2 * ((s^(-(1/2):ℝ) + s^(1:ℝ)) * Real.exp (s/2)) := by
  have r0 : 0 < √s := Real.sqrt_pos.2 hs
  have t0 : 0 < √t := Real.sqrt_pos.2 ht
  have sq := Real.sq_sqrt hs.le
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul hs.le] at h1
  rw [Real.sqrt_mul hs.le] at h2
  rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow, Real.rpow_one]
  have E : Real.exp w ≤ Real.exp 2 * Real.exp (s/2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  set r := √s
  set b := √t
  have one : 1 ≤ r⁻¹ + s := by
    rcases le_total r 1 with h | h
    · linarith [(one_le_inv₀ r0).2 h]
    · nlinarith [inv_pos.2 r0]
  have two : r ≤ r⁻¹ + s := by
    rcases le_total r 1 with h | h
    · linarith [(one_le_inv₀ r0).2 h]
    · nlinarith [inv_pos.2 r0]
  have M : u * v ≤ (K+2/b)*(t+2*K+4*b)*(r⁻¹ + s) := by
    calc u*v ≤ (K + 2*(1/(r*b))) * (s*t + 2*(K + 2*(r*b))) := mul_le_mul h1 h2 v0 (hu.trans h1)
      _ = K*t*s + 2*K^2 + 4*K*b*r + 2/b*(t*r) + 4*K/b*r⁻¹ + 8 := by
          have : s = r^2 := sq.symm
          rw [this]; field_simp; ring
      _ ≤ K*t*(r⁻¹+s) + 2*K^2*(r⁻¹+s) + 4*K*b*(r⁻¹+s) + 2/b*(t*(r⁻¹+s)) + 4*K/b*(r⁻¹+s) + 8*(r⁻¹+s) := by
          have i0 := (inv_pos.2 r0).le
          have a1 : K*t*s ≤ K*t*(r⁻¹+s) := by gcongr; linarith
          have a2 : 2*K^2 ≤ 2*K^2*(r⁻¹+s) := le_mul_of_one_le_right (by positivity) one
          have a3 : 4*K*b*r ≤ 4*K*b*(r⁻¹+s) := by gcongr
          have a4 : 2/b*(t*r) ≤ 2/b*(t*(r⁻¹+s)) := by gcongr
          have a5 : 4*K/b*r⁻¹ ≤ 4*K/b*(r⁻¹+s) := by gcongr; linarith
          linarith
      _ = _ := by field_simp; ring
  calc u * (v * Real.exp w) = u*v*Real.exp w := by ring
    _ ≤ (K+2/b)*(t+2*K+4*b)*(r⁻¹ + s) * (Real.exp 2 * Real.exp (s/2)) :=
        mul_le_mul M E (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

section
variable {Ω : Type*} [MeasurableSpace Ω]
/-- The exponent y. -/
def ey (μ : Measure Ω) (X : Ω → ℝ) (d η t s : ℝ) : ℝ := s*t*η + d * lap μ X (s*t/d)
/-- The exponent z. -/
def ez (μ : Measure Ω) (X : Ω → ℝ) (d q η t s : ℝ) : ℝ := s/(t*q)*η + d * lap μ X (s/(t*q)/d)

end

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {d q η ε K t s : ℝ}
  (mX : AEMeasurable X μ) (hX : ∀ᵐ i ∂μ, 0 < X i)
include mX

lemma ey_meas : Measurable (ey μ X d η t) := ((measurable_id.mul_const t).mul_const _).add
  (((lap_meas mX).comp ((measurable_id.mul_const t).div_const _)).const_mul _)
lemma ez_meas : Measurable (ez μ X d q η t) := ((measurable_id.div_const _).mul_const _).add
  (((lap_meas mX).comp ((measurable_id.div_const _).div_const _)).const_mul _)

include hX

lemma lap_le_one (hs : 0 ≤ s) : lap μ X s ≤ 1 := by
  rw [lap_eq mX (hX.mono fun _ h => h.le) hs]
  linarith [integral_nonneg (μ := μ) fun i => (Real.exp_pos (-(s * X i))).le]

/-- The inequalities that hold for small ε. -/
structure Good (μ : Measure Ω) (X : Ω → ℝ) (d q η ε K t : ℝ) : Prop where
  eps : 0 < ε
  q1 : 1/2 ≤ q
  d1 : 1 ≤ d
  d2 : d ≤ 2
  eta : 0 < η
  eta1 : η ≤ ε
  eta2 : t*η ≤ 1/2
  bound : ∀ s, 0 ≤ s → ε⁻¹ * lap μ X s ≤ K + 2*√s

variable (G : Good μ X d q η ε K t) (ht : 0 < t) (hs : 0 < s)
include G ht hs

omit [IsProbabilityMeasure μ] mX in
lemma z_bounds : 0 ≤ ez μ X d q η t s ∧ ez μ X d q η t s/ε ≤ 2*s/t + 2*(K + 2*√(2*s/t)) := by
  obtain ⟨e0, q1, d1, d2, h0, h1, h2, B⟩ := G
  have q0 : 0 < q := by linarith
  have h0 := h0.le
  have u0 : 0 ≤ s/(t*q)/d := by positivity
  have a0 : 0 ≤ lap μ X (s/(t*q)/d) := lap_nonneg (hX.mono fun _ h => h.le) u0
  have u1 : s/(t*q) ≤ 2*s/t := by rw [div_le_div_iff₀ (by positivity) ht]; nlinarith [mul_pos hs ht]
  have u2 : s/(t*q)/d ≤ 2*s/t := (div_le_self (by positivity) d1).trans u1
  refine ⟨by simp only [ez]; positivity, ?_⟩
  have e : ez μ X d q η t s/ε = s/(t*q)*(η/ε) + d * (ε⁻¹ * lap μ X (s/(t*q)/d)) := by
      simp only [ez]; field_simp
  have r1 : η/ε ≤ 1 := (div_le_one e0).2 h1
  rw [e]
  refine add_le_add ?_ (mul_le_mul d2 ((B _ u0).trans ?_) (by positivity) (by norm_num))
  · exact (mul_le_mul u1 r1 (by positivity) (by positivity)).trans (mul_one _).le
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt u2) (by norm_num))

/-- The dominating function of the first integral. -/
def dom1 (K t s : ℝ) : ℝ := (K+2/√t)*(t+2*K+4*√t)*Real.exp 2 * ((s^(-(1/2):ℝ) + s^(1:ℝ)) * Real.exp (s/2))

omit [IsProbabilityMeasure μ] mX hX G ht hs in
lemma dom1_int : Integrable (dom1 K t) expo := by
  refine Integrable.const_mul ?_ _
  simp only [add_mul]
  exact (expo_half (by norm_num)).add (expo_half (by norm_num))

lemma y_bounds (hK : 0 ≤ K) : 0 ≤ ey μ X d η t s ∧ 0 ≤ ε⁻¹ * phi μ X (s*t) ∧
    ‖ε⁻¹ * phi μ X (s*t) * ((Real.exp (ey μ X d η t s) - 1)/ε)‖ ≤ dom1 K t s := by
  obtain ⟨e0, q1, d1, d2, h0, h1, h2, B⟩ := G
  have h0 := h0.le
  have st := mul_pos hs ht
  have u0 : 0 ≤ s*t/d := by positivity
  have a0 : 0 ≤ lap μ X (s*t/d) := lap_nonneg (hX.mono fun _ h => h.le) u0
  have a1 := lap_le_one mX hX u0
  have y0 : 0 ≤ ey μ X d η t s := by simp only [ey]; positivity
  have f0 := (phi_le_one mX hX st.le).1
  have f1 : 0 ≤ ε⁻¹ * phi μ X (s*t) := by positivity
  refine ⟨y0, f1, ?_⟩
  have M := dominate (w := ey μ X d η t s) hK ht hs f1 (v := ey μ X d η t s/ε) ?_ ?_ ?_ (by positivity)
  · rw [Real.norm_of_nonneg (mul_nonneg f1 (div_nonneg (by linarith [Real.one_le_exp y0]) e0.le))]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ f1) M
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ e0.le
    have := Real.add_one_le_exp (-(ey μ X d η t s))
    have e : Real.exp (-(ey μ X d η t s)) * Real.exp (ey μ X d η t s) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (ey μ X d η t s)]
  · exact (mul_le_mul_of_nonneg_left (phi_le_lap mX hX st) (inv_pos.2 e0).le).trans (B _ (by positivity))
  · have e : ey μ X d η t s/ε = s*t*(η/ε) + d * (ε⁻¹ * lap μ X (s*t/d)) := by simp only [ey]; field_simp
    have r1 : η/ε ≤ 1 := (div_le_one e0).2 h1
    rw [e]
    refine add_le_add ?_ (mul_le_mul d2 ((B _ u0).trans ?_) (by positivity) (by norm_num))
    · exact (mul_le_mul_of_nonneg_left r1 st.le).trans (mul_one _).le
    · exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_self st.le d1)) (by norm_num))
  · simp only [ey]; nlinarith

omit [IsProbabilityMeasure μ] mX in
lemma z_quad : ‖(Real.exp (-(ez μ X d q η t s)) - 1 + ez μ X d q η t s)/ε^2‖ ≤ 6*(2/t)^2*s^2 + 6*K^2 +
    24*(2/t)*s := by
  obtain ⟨z0, b⟩ := z_bounds hX G ht hs
  have e0 := G.eps
  set z := ez μ X d q η t s
  have L := Real.add_one_le_exp (-z)
  have U : Real.exp (-z) - 1 + z ≤ z^2/2 := by
    have := Real.quadratic_le_exp_of_nonneg z0
    have e : Real.exp (-z) * Real.exp z = 1 := by rw [← Real.exp_add]; simp
    have p0 := Real.exp_pos (-z)
    have : Real.exp (-z) * (1 + z + z^2/2) ≤ 1 := (mul_le_mul_of_nonneg_left this p0.le).trans e.le
    have : Real.exp (-z) * (1 + z + z^2/2) ≤ (1 - z + z^2/2) * (1 + z + z^2/2) := by
        nlinarith [pow_nonneg z0 4]
    linarith [le_of_mul_le_mul_right this (by positivity)]
  rw [Real.norm_of_nonneg (div_nonneg (by linarith) (sq_nonneg _))]
  refine (div_le_div_of_nonneg_right U (sq_nonneg _)).trans ?_
  rw [show z^2/2/ε^2 = (z/ε)^2/2 by rw [div_pow]; ring]
  have r := Real.sq_sqrt (show 0 ≤ 2*s/t by positivity)
  have := pow_le_pow_left₀ (div_nonneg z0 e0.le) b 2
  set w := √(2*s/t)
  rw [← r] at this
  rw [show 6*(2/t)^2*s^2 + 6*K^2 + 24*(2/t)*s = 6*(2*s/t)^2 + 6*K^2 + 24*(2*s/t) by ring, ← r]
  nlinarith [sq_nonneg (w^2 - 2*K), sq_nonneg (w^2 - 4*w), sq_nonneg (2*K - 4*w), sq_nonneg (w^2)]

end

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : Inputs Ω} {d : ℝ≥0}
    {q η ε K t : ℝ}

/-- The closed equation, with its terms ordered by size. -/
theorem identity (h : Law μ d q η p) (hX : ∀ᵐ i ∂μ, 0 < p.X q i) (G : Good μ (p.X q) d q η ε K t)
    (ht : 0 < t) (hK : 0 ≤ K) :
    ∫ s, ε⁻¹ * phi μ (p.X q) (s*t) * ((Real.exp (ey μ (p.X q) d η t s) - 1)/ε) ∂expo +
      ∫ s, (Real.exp (-(ez μ (p.X q) d q η t s)) - 1 + ez μ (p.X q) d q η t s)/ε^2 ∂expo =
    ((d:ℝ) * sti μ (p.X q) (t*q*d) - sti μ (p.X q) t)/ε^2 + t⁻¹*(q⁻¹*(η/ε^2)) := by
  have mX : AEMeasurable (p.X q) μ := (h.children 0).aemeasurable_snd
  have nn : ∀ᵐ i ∂μ, 0 ≤ p.X q i := h.nonneg
  have e0 := G.eps
  have q0 : 0 < q := by linarith [G.q1]
  have d0 : 0 < (d:ℝ) := by linarith [G.d1]
  have h0 := G.eta.le
  have C := closed_equation h d0 q0 G.eta ht
  have P := expo_phi mX hX ht
  have L := expo_lap mX nn (t := t*q*d) (by positivity)
  set y := ey μ (p.X q) d η t with hy
  set z := ez μ (p.X q) d q η t with hz
  change ∫ s, phi μ (p.X q) (s*t) * Real.exp (y s) ∂expo = 1 - ∫ s, Real.exp (-(z s)) ∂expo at C
  have mf : Measurable fun s : ℝ => phi μ (p.X q) (s*t) := (phi_meas mX).comp (measurable_id.mul_const t)
  have my : Measurable y := ey_meas mX
  have mz : Measurable z := ez_meas mX
  have i1 : Integrable (fun s => phi μ (p.X q) (s*t)) expo := by
    refine .of_bound mf.aestronglyMeasurable 1 (expo_pos.mono fun s hs => ?_)
    obtain ⟨a, b⟩ := phi_le_one mX hX (mul_pos hs ht).le
    rwa [Real.norm_of_nonneg a]
  have i2 : Integrable (fun s => ε⁻¹ * phi μ (p.X q) (s*t) * ((Real.exp (y s) - 1)/ε)) expo :=
    dom1_int.mono' ((mf.const_mul _).mul ((my.exp.sub_const 1).div_const _)).aestronglyMeasurable
      (expo_pos.mono fun s hs => (y_bounds mX hX G ht hs hK).2.2)
  have i3 : Integrable (fun s => Real.exp (-(z s))) expo := by
    refine .of_bound mz.neg.exp.aestronglyMeasurable 1 (expo_pos.mono fun s hs => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (z_bounds hX G ht hs).1)
  have S1 := expo_pow 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at S1
  have i4 : Integrable (fun s => lap μ (p.X q) (s/(t*q*d))) expo := by
    refine .of_bound ((lap_meas mX).comp (measurable_id.div_const _)).aestronglyMeasurable 1
        (expo_pos.mono fun s hs => ?_)
    have u : 0 ≤ s/(t*q*d) := by positivity
    rw [Real.norm_of_nonneg (lap_nonneg nn u)]
    exact lap_le_one mX hX u
  have ze : z = fun s => s*(η/(t*q)) + d * lap μ (p.X q) (s/(t*q*d)) := by
    funext s; simp only [hz, ez, div_div]; ring
  have i5 : Integrable z expo := by rw [ze]; exact (S1.1.mul_const _).add (i4.const_mul _)
  have Z : ∫ s, z s ∂expo = η/(t*q) + d * sti μ (p.X q) (t*q*d) := by
    rw [ze, integral_add (S1.1.mul_const _) (i4.const_mul _), integral_mul_const, S1.2, one_mul,
        integral_const_mul, L]
  have I1 : ∫ s, phi μ (p.X q) (s*t) * Real.exp (y s) ∂expo =
      ε^2 * ∫ s, ε⁻¹ * phi μ (p.X q) (s*t) * ((Real.exp (y s) - 1)/ε) ∂expo + sti μ (p.X q) t := by
    rw [← P, ← integral_const_mul, ← integral_add (i2.const_mul _) i1]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only
    field_simp
    ring
  have I2 : ∫ s, (Real.exp (-(z s)) - 1 + z s)/ε^2 ∂expo = (∫ s, Real.exp (-(z s)) ∂expo - 1 + ∫ s,
      z s ∂expo)/ε^2 := by
    have i6 : Integrable (fun s => Real.exp (-(z s)) - 1) expo := i3.sub (integrable_const _)
    rw [integral_div, integral_add i6 i5, integral_sub i3 (integrable_const _)]
    simp
  rw [I2, Z]
  rw [I1] at C
  generalize ∫ s, ε⁻¹ * phi μ (p.X q) (s*t) * ((Real.exp (y s) - 1)/ε) ∂expo = T at C ⊢
  rw [show ∫ s, Real.exp (-(z s)) ∂expo = 1 - (ε^2 * T + sti μ (p.X q) t) by linarith]
  field_simp
  ring

end SparseLaw.Slightly
