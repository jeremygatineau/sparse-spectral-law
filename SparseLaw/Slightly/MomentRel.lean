module

public import SparseLaw.Slightly.HighMoments
public import SparseLaw.Slightly.Unique
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Relations between the moments

Let m_k be the moments of the fixed law for x ≤ 1. By the recursion

  (3 + k - k x) m_k = E(X₁+X₂)^k + 2 E(X₁/(1+X₁X₂))^k   for k ≥ 1.

For a, b > 0 bound the powers of a/(1+ab) and the ratio ab/(1+ab) by polynomials in a and b. Their means are
sums of products of moments. This gives the relations `Rel` between m₁, ..., m₅ and g = E[XX'/(1+XX')]
(`Fixed.rel`). -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly

/-- The relations between the first five moments, with g = E[XX'/(1+XX')]. -/
structure Rel (x a m₂ m₃ m₄ m₅ g : ℝ) : Prop where
  pos : 0 < a
  jensen : a^2 ≤ m₂
  nonneg₃ : 0 ≤ m₃
  nonneg₄ : 0 ≤ m₄
  nonneg₅ : 0 ≤ m₅
  one_lower : m₂*a - m₃*m₂ ≤ x*a/2
  one_upper : x*a/2 ≤ m₂*a - m₃*m₂ + m₄*m₃
  one_bound : x*a/2 ≤ m₂*a
  one_size : ∀ s, (2*s-s^2)*(m₂*a) - s^2*(m₃*m₂) ≤ x*a/2
  two_lower : 2*a^2 - 4*(m₃*a) ≤ (1-2*x)*m₂
  two_upper : (1-2*x)*m₂ ≤ 2*a^2 - 4*(m₃*a) + 6*(m₄*m₂)
  two_size : (1-2*x)*m₂ ≤ 2*a^2
  three_lower : 6*(m₂*a) - 6*(m₄*a) ≤ (2-3*x)*m₃
  three_upper : (2-3*x)*m₃ ≤ 6*(m₂*a)
  four : (3-4*x)*m₄ ≤ 8*(m₃*a) + 6*m₂^2
  five : (4-5*x)*m₅ ≤ 10*(m₄*a) + 20*(m₂*m₃)
  four_lower : 8*(m₃*a) + 6*m₂^2 - 8*(m₅*a) ≤ (3-4*x)*m₄
  three_next : (2-3*x)*m₃ ≤ 6*(m₂*a) - 6*(m₄*a) + 12*(m₅*m₂)
  two_next : 2*a^2 - 4*(m₃*a) + 6*(m₄*m₂) - 8*(m₅*m₃) ≤ (1-2*x)*m₂
  one_next : m₂*a - m₃*m₂ + m₄*m₃ - m₅*m₄ ≤ x*a/2
  flow_next : a^2 - m₂^2 + m₃^2 - m₄^2 ≤ g
  flow_lower : a^2 - m₂^2 ≤ g
  flow_upper : g ≤ a^2 - m₂^2 + m₃^2

/-! ### The equations -/

/-- A monomial. -/
private def mn (j k : ℕ) (z : ℝ≥0∞ × ℝ≥0∞) : ℝ := z.1.toReal^j * z.2.toReal^k

/-- The mean of a polynomial with four monomials. -/
private lemma poly {ν : Measure ℝ≥0∞} [IsProbabilityMeasure ν] (i : ∀ k ≤ 5,
    Integrable (fun X => X.toReal^k) ν)
    (r₁ : ℝ) (e₁ f₁ : ℕ) (r₂ : ℝ) (e₂ f₂ : ℕ) (r₃ : ℝ) (e₃ f₃ : ℕ) (r₄ : ℝ) (e₄ f₄ : ℕ)
    (h1 : e₁ ≤ 5 := by norm_num) (k1 : f₁ ≤ 5 := by norm_num) (h2 : e₂ ≤ 5 := by norm_num)
        (k2 : f₂ ≤ 5 := by norm_num)
    (h3 : e₃ ≤ 5 := by norm_num) (k3 : f₃ ≤ 5 := by norm_num) (h4 : e₄ ≤ 5 := by norm_num)
        (k4 : f₄ ≤ 5 := by norm_num) :
    Integrable (fun z => r₁*mn e₁ f₁ z + r₂*mn e₂ f₂ z + r₃*mn e₃ f₃ z + r₄*mn e₄ f₄ z) (ν.prod ν) ∧
    ∫ z, (r₁*mn e₁ f₁ z + r₂*mn e₂ f₂ z + r₃*mn e₃ f₃ z + r₄*mn e₄ f₄ z) ∂ν.prod ν =
      r₁*(mo ν e₁*mo ν f₁) + r₂*(mo ν e₂*mo ν f₂) + r₃*(mo ν e₃*mo ν f₃) + r₄*(mo ν e₄*mo ν f₄) := by
  have M {j k : ℕ} (hj : j ≤ 5) (hk : k ≤ 5) : Integrable (mn j k) (ν.prod ν) ∧ ∫ z, mn j k z ∂ν.prod ν =
      mo ν j * mo ν k :=
    ⟨(i j hj).mul_prod (i k hk), integral_prod_mul (fun X : ℝ≥0∞ => X.toReal^j) fun X : ℝ≥0∞ => X.toReal^k⟩
  have a1 := (M h1 k1).1.const_mul r₁
  have a2 := (M h2 k2).1.const_mul r₂
  have a3 := (M h3 k3).1.const_mul r₃
  have a4 := (M h4 k4).1.const_mul r₄
  have b2 : Integrable (fun z => r₁*mn e₁ f₁ z + r₂*mn e₂ f₂ z) (ν.prod ν) := a1.add a2
  have b3 : Integrable (fun z => r₁*mn e₁ f₁ z + r₂*mn e₂ f₂ z + r₃*mn e₃ f₃ z) (ν.prod ν) := b2.add a3
  refine ⟨b3.add a4, ?_⟩
  rw [integral_add b3 a4, integral_add b2 a3, integral_add a1 a2, integral_const_mul, integral_const_mul,
      integral_const_mul,
    integral_const_mul, (M h1 k1).2, (M h2 k2).2, (M h3 k3).2, (M h4 k4).2]

/-- **The relations between the moments.** -/
lemma Fixed.rel {x : ℝ} {ν : Measure ℝ≥0∞} (F : Fixed (x-1) ν) (hx : x ≤ 1) :
    Rel x (mo ν 1) (mo ν 2) (mo ν 3) (mo ν 4) (mo ν 5) (∫ z, fl z.1 z.2 ∂ν.prod ν) := by
  have := F.prob
  have hc : x - 1 ≤ 0 := by linarith
  have i k (_ : k ≤ 5) := F.mo_int hc k
  have m0 : mo ν 0 = 1 := by simp [mo]
  have pos : ∀ᵐ z ∂ν.prod ν, 0 < z.1.toReal ∧ 0 < z.2.toReal := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae F.tame.ne,
        Measure.quasiMeasurePreserving_snd.ae F.tame.ne] with z a b
    exact ⟨ENNReal.toReal_pos a.1 a.2, ENNReal.toReal_pos b.1 b.2⟩
  let T (k : ℕ) (z : ℝ≥0∞ × ℝ≥0∞) : ℝ := (z.1.toReal/(1+z.1.toReal*z.2.toReal))^k
  have I {k : ℕ} (hk : k ≤ 5) : Integrable (T k) (ν.prod ν) := by
    have m : Measurable (T k) := by fun_prop
    refine ((i k hk).comp_fst ν).mono' m.aestronglyMeasurable (pos.mono fun z ⟨a, b⟩ => ?_)
    simp only [T]
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact div_le_self a.le (by nlinarith)
  have J : Integrable (fun z : ℝ≥0∞ × ℝ≥0∞ => fl z.1 z.2) (ν.prod ν) :=
    .of_bound fl_meas.aestronglyMeasurable 1 (.of_forall fun z => by
      rw [Real.norm_of_nonneg (fl_mem _ _).1]; exact (fl_mem _ _).2)
  -- the sums
  have S1 : ∫ z, (z.1.toReal+z.2.toReal)^1 ∂ν.prod ν = 2*mo ν 1 := by
    have := (poly i 1 1 0 1 0 1 0 0 0 0 0 0).2
    rw [m0] at this
    rw [← sub_eq_zero, ← sub_eq_zero.2 this]
    congr 1
    · congr 1; funext z; simp only [mn]; ring
    · ring
  have S2 : ∫ z, (z.1.toReal+z.2.toReal)^2 ∂ν.prod ν = 2*mo ν 2 + 2*mo ν 1^2 := by
    have := (poly i 1 2 0 2 1 1 1 0 2 0 0 0).2
    rw [m0] at this
    rw [← sub_eq_zero, ← sub_eq_zero.2 this]
    congr 1
    · congr 1; funext z; simp only [mn]; ring
    · ring
  have S3 : ∫ z, (z.1.toReal+z.2.toReal)^3 ∂ν.prod ν = 2*mo ν 3 + 6*(mo ν 2*mo ν 1) := by
    have := (poly i 1 3 0 3 2 1 3 1 2 1 0 3).2
    rw [m0] at this
    rw [← sub_eq_zero, ← sub_eq_zero.2 this]
    congr 1
    · congr 1; funext z; simp only [mn]; ring
    · ring
  have S4 : ∫ z, (z.1.toReal+z.2.toReal)^4 ∂ν.prod ν = 2*mo ν 4 + 8*(mo ν 3*mo ν 1) + 6*mo ν 2^2 := by
    have a := poly i 1 4 0 4 3 1 6 2 2 4 1 3
    have b := poly i 1 0 4 0 0 0 0 0 0 0 0 0
    have := integral_add a.1 b.1
    rw [a.2, b.2, m0] at this
    rw [← sub_eq_zero, ← sub_eq_zero.2 this]
    congr 1
    · congr 1; funext z; simp only [mn]; ring
    · ring
  have S5 : ∫ z, (z.1.toReal+z.2.toReal)^5 ∂ν.prod ν =
      2*mo ν 5 + 10*(mo ν 4*mo ν 1) + 20*(mo ν 3*mo ν 2) := by
    have a := poly i 1 5 0 5 4 1 10 3 2 10 2 3
    have b := poly i 5 1 4 1 0 5 0 0 0 0 0 0
    have := integral_add a.1 b.1
    rw [a.2, b.2, m0] at this
    rw [← sub_eq_zero, ← sub_eq_zero.2 this]
    congr 1
    · congr 1; funext z; simp only [mn]; ring
    · ring
  have E5 := F.mo_eq hc 5
  rw [S5] at E5
  change _ = _ + 2 * ∫ z, T 5 z ∂ν.prod ν at E5
  have E1 := F.mo_eq hc 1
  have E2 := F.mo_eq hc 2
  have E3 := F.mo_eq hc 3
  have E4 := F.mo_eq hc 4
  rw [S1] at E1
  rw [S2] at E2
  rw [S3] at E3
  rw [S4] at E4
  change _ = _ + 2 * ∫ z, T 1 z ∂ν.prod ν at E1
  change _ = _ + 2 * ∫ z, T 2 z ∂ν.prod ν at E2
  change _ = _ + 2 * ∫ z, T 3 z ∂ν.prod ν at E3
  change _ = _ + 2 * ∫ z, T 4 z ∂ν.prod ν at E4
  push_cast at E1 E2 E3 E4 E5
  -- comparison of integrals
  have lo {f g : ℝ≥0∞ × ℝ≥0∞ → ℝ} {m : ℝ} (a : Integrable f (ν.prod ν) ∧ ∫ z, f z ∂ν.prod ν = m)
      (b : Integrable g (ν.prod ν))
      (l : ∀ z, 0 < z.1.toReal → 0 < z.2.toReal → f z ≤ g z) : m ≤ ∫ z, g z ∂ν.prod ν :=
    a.2.symm.trans_le (integral_mono_ae a.1 b (pos.mono fun z h => l z h.1 h.2))
  have up {f g : ℝ≥0∞ × ℝ≥0∞ → ℝ} {m : ℝ} (a : Integrable f (ν.prod ν) ∧ ∫ z, f z ∂ν.prod ν = m)
      (b : Integrable g (ν.prod ν))
      (l : ∀ z, 0 < z.1.toReal → 0 < z.2.toReal → g z ≤ f z) : ∫ z, g z ∂ν.prod ν ≤ m :=
    (integral_mono_ae b a.1 (pos.mono fun z h => l z h.1 h.2)).trans_eq a.2
  have p1 : 0 < mo ν 1 := by
    refine (integral_pos_iff_support_of_nonneg_ae (.of_forall fun X => by positivity) (i 1 (by norm_num))).2 ?_
    exact lt_of_lt_of_le (by simp : (0:ℝ≥0∞) < ν univ) (measure_mono_ae (F.tame.ne.mono fun X h _ => by
      have := ENNReal.toReal_pos h.1 h.2
      exact (pow_pos this 1).ne'))
  have L1 := lo (poly i 1 1 0 (-1) 2 1 1 3 2 (-1) 4 3) (I (k := 1) (by norm_num)) fun z hp hq => by
    simp only [mn, T]
    generalize z.1.toReal = p, z.2.toReal = q at *
    simp only [pow_one]
    rw [le_div_iff₀ (by positivity), ← sub_nonneg]
    refine le_of_le_of_eq (by positivity : 0 ≤ p^5*q^4) (by ring)
  have U1 := up (poly i 1 1 0 (-1) 2 1 1 3 2 0 0 0) (I (k := 1) (by norm_num)) fun z hp hq => by
    simp only [mn, T]
    generalize z.1.toReal = p, z.2.toReal = q at *
    simp only [pow_one]
    rw [div_le_iff₀ (by positivity), ← sub_nonneg]
    refine le_of_le_of_eq (by positivity : 0 ≤ p^4*q^3) (by ring)
  have D1 := lo (poly i 1 1 0 (-1) 2 1 0 0 0 0 0 0) (I (k := 1) (by norm_num)) fun z hp hq => by
    simp only [mn, T, pow_one]
    generalize z.1.toReal = p, z.2.toReal = q at *
    rw [le_div_iff₀ (by positivity), ← sub_nonneg]
    refine le_of_le_of_eq (by positivity : 0 ≤ p^3*q^2) (by ring)
  have V1 (s : ℝ) := up (poly i 1 1 0 (-(2*s-s^2)) 2 1 (s^2) 3 2 0 0 0)
      (I (k := 1) (by norm_num)) fun z hp hq => by
    simp only [mn, T]
    generalize z.1.toReal = p, z.2.toReal = q at *
    simp only [pow_one]
    rw [div_le_iff₀ (by positivity), ← sub_nonneg]
    refine le_of_le_of_eq (by positivity : 0 ≤ p^2*q*(1-s*(1+p*q))^2) (by ring)
  have L2 := lo (poly i 1 2 0 (-2) 3 1 0 0 0 0 0 0) (I (k := 2) (by norm_num)) fun z hp hq => by
    simp only [mn, T]
    generalize z.1.toReal = p, z.2.toReal = q at *
    rw [div_pow, le_div_iff₀ (by positivity), ← sub_nonneg]
    refine le_of_le_of_eq (by positivity : 0 ≤ p^4*q^2*(3+2*(p*q))) (by ring)
  have U2 := up (poly i 1 2 0 (-2) 3 1 3 4 2 0 0 0) (I (k := 2) (by norm_num)) fun z hp hq => by
    simp only [mn, T]
    generalize z.1.toReal = p, z.2.toReal = q at *
    rw [div_pow, div_le_iff₀ (by positivity), ← sub_nonneg]
    refine le_of_le_of_eq (by positivity : 0 ≤ p^5*q^3*(4+3*(p*q))) (by ring)
  have L3 := lo (poly i 1 3 0 (-3) 4 1 0 0 0 0 0 0) (I (k := 3) (by norm_num)) fun z hp hq => by
    simp only [mn, T]
    generalize z.1.toReal = p, z.2.toReal = q at *
    rw [div_pow, le_div_iff₀ (by positivity), ← sub_nonneg]
    refine le_of_le_of_eq (by positivity : 0 ≤ p^5*q^2*(6+8*(p*q)+3*(p*q)^2)) (by ring)
  have U {k : ℕ} (hk : k ≤ 5) : ∫ z, T k z ∂ν.prod ν ≤ mo ν k := by
    refine (up (poly i 1 k 0 0 0 0 0 0 0 0 0 0 hk) (I hk) fun z hp hq => ?_).trans_eq (by rw [m0]; ring)
    simp only [mn, T]
    generalize z.1.toReal = p, z.2.toReal = q at *
    refine (pow_le_pow_left₀ (by positivity) (div_le_self hp.le (by nlinarith : 1 ≤ 1+p*q)) k).trans_eq
        (by ring)
  have W2 := U (k := 2) (by norm_num)
  have U3 := U (k := 3) (by norm_num)
  have U4 := U (k := 4) (by norm_num)
  have L0 := lo (poly i 1 1 1 (-1) 2 2 0 0 0 0 0 0) J fun z hp hq => by
    simp only [mn, fl, flow]
    generalize z.1.toReal = p, z.2.toReal = q at *
    rw [le_div_iff₀ (by positivity), ← sub_nonneg]
    refine le_of_le_of_eq (by positivity : 0 ≤ (p*q)^3) (by ring)
  have U0 := up (poly i 1 1 1 (-1) 2 2 1 3 3 0 0 0) J fun z hp hq => by
    simp only [mn, fl, flow]
    generalize z.1.toReal = p, z.2.toReal = q at *
    rw [div_le_iff₀ (by positivity), ← sub_nonneg]
    refine le_of_le_of_eq (by positivity : 0 ≤ (p*q)^4) (by ring)
  have U5 := U (k := 5) (by norm_num)
  have L4 := lo (poly i 1 4 0 (-4) 5 1 0 0 0 0 0 0) (I (k := 4) (by norm_num)) fun z hp hq => by
    simp only [mn, T]
    generalize z.1.toReal = p, z.2.toReal = q at *
    rw [div_pow, le_div_iff₀ (by positivity), ← sub_nonneg]
    ring_nf
    positivity
  have V3 := up (poly i 1 3 0 (-3) 4 1 6 5 2 0 0 0) (I (k := 3) (by norm_num)) fun z hp hq => by
    simp only [mn, T]
    generalize z.1.toReal = p, z.2.toReal = q at *
    rw [div_pow, div_le_iff₀ (by positivity), ← sub_nonneg]
    ring_nf
    positivity
  have V2 := lo (poly i 1 2 0 (-2) 3 1 3 4 2 (-4) 5 3) (I (k := 2) (by norm_num)) fun z hp hq => by
    simp only [mn, T]
    generalize z.1.toReal = p, z.2.toReal = q at *
    rw [div_pow, le_div_iff₀ (by positivity), ← sub_nonneg]
    ring_nf
    positivity
  have a := poly i 1 1 0 (-1) 2 1 1 3 2 (-1) 4 3
  have b := poly i 1 5 4 0 0 0 0 0 0 0 0 0
  have V := up ⟨a.1.add b.1, (integral_add a.1 b.1).trans (congrArg₂ (· + ·) a.2 b.2)⟩
      (I (k := 1) (by norm_num)) fun z hp hq => by
    simp only [mn, T, pow_one, Pi.add_apply]
    generalize z.1.toReal = p, z.2.toReal = q at *
    rw [div_le_iff₀ (by positivity), ← sub_nonneg]
    refine le_of_le_of_eq (by positivity : 0 ≤ p^6*q^5) (by ring)
  have V0 := lo (poly i 1 1 1 (-1) 2 2 1 3 3 (-1) 4 4) J fun z hp hq => by
    simp only [mn, fl, flow]
    generalize z.1.toReal = p, z.2.toReal = q at *
    rw [le_div_iff₀ (by positivity), ← sub_nonneg]
    refine le_of_le_of_eq (by positivity : 0 ≤ (p*q)^5) (by ring)
  have Q := lo (poly i 0 0 0 0 0 0 0 0 0 0 0 0) (poly i 1 2 0 (-2) 1 1 1 0 2 0 0 0).1 fun z hp hq => by
    simp only [mn]
    generalize z.1.toReal = p, z.2.toReal = q at *
    refine le_of_eq_of_le (by ring) ((sq_nonneg (p-q)).trans_eq (by ring))
  rw [(poly i 1 2 0 (-2) 1 1 1 0 2 0 0 0).2] at Q
  simp only [m0, mul_one, one_mul, add_zero] at L1 U1 D1 V1 L2 U2 L3 L0 U0 Q L4 V3 V2 V V0
  exact {
    pos := p1
    jensen := by linarith
    nonneg₃ := integral_nonneg fun X => by positivity
    nonneg₄ := integral_nonneg fun X => by positivity
    nonneg₅ := integral_nonneg fun X => by positivity
    one_lower := by linarith
    one_upper := by linarith
    one_bound := by linarith
    one_size := fun s => by linarith [V1 s]
    two_lower := by linarith
    two_upper := by linarith
    two_size := by linarith
    three_lower := by linarith
    three_upper := by linarith
    four := by linarith
    five := by linarith only [E5, U5]
    four_lower := by linarith only [E4, L4]
    three_next := by linarith only [E3, V3]
    two_next := by linarith only [E2, V2]
    one_next := by linarith only [E1, V]
    flow_next := by linarith only [V0]
    flow_lower := by linarith
    flow_upper := by linarith }

end SparseLaw.Slightly
