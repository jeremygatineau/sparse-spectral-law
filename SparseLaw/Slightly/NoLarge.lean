module

public import SparseLaw.Slightly.Relations
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section


/-! # A fixed law cannot almost escape

At infinity and zero, with masses 1/3 and 2/3, the two parts of a law solve the recursion in a trivial way.
Here a fixed law close to this solution is excluded (`no_large`): if P(X ≥ 1) is within γ² of 1/3, then E
x^γ + E y^γ < 1/γ², for a small power γ that depends only on a bound for c ≥ -1/2.

In the limit γ → 0 the inequalities are the following. Let A = E log x, B = E log y (with the masses) and
let a, b, b' be the logarithmic means of x+x', x+y, y+y'. The recursion gives 2A + B ≤ 2(a-b)/3 - b'/3 + 2A
+ 4B/3, and negative type gives a - b ≤ -b'/4. So b' ≤ 2B/3. But log(y+y') is at least the mean of log y and
log y' plus log 2. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly

private lemma err {t g u C T : ℝ} (ht : |t| ≤ g) (hu : 0 ≤ u) (h : u ≤ C*T) : -(C*(g*T)) ≤ t*u ∧ t*u ≤
    C*(g*T) := by
  refine abs_le.1 ?_
  rw [abs_mul, abs_of_nonneg hu]
  calc |t| * u ≤ g * (C*T) := mul_le_mul ht h hu ((abs_nonneg t).trans ht)
    _ = C*(g*T) := by ring

private lemma err' {g u C T : ℝ} (hg : 0 ≤ g) (h : u ≤ C*T) : (1+g)*u ≤ u + C*(g*T) := by
  linarith only [mul_le_mul_of_nonneg_left h hg]

private lemma err2 {θ G u : ℝ} (t0 : 0 ≤ θ) (t1 : θ ≤ 1) (G0 : 0 ≤ G) (h1 : -G ≤ u) : -(2*G) ≤ (1+θ)*u := by
  rcases le_total 0 u with h | h
  · linarith only [mul_nonneg (add_nonneg zero_le_one t0) h, G0]
  · have : (1+θ) ≤ 2 := by linarith only [t1]
    linarith only [mul_le_mul_of_nonpos_right this h, h1]

/-- Negative type for masses close to 1/3 and 2/3. -/
private lemma approx_limit {a b b' t g T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : 0 ≤ b') (ht : |t| ≤ g)
    (g1 : g ≤ 1/100) (hG : 0 ≤ g*T)
    (b2 : b ≤ 2*T) (b3 : b' ≤ 3*T)
    (e7 : (1-(1/3+t))^2*a + (1/3+t)^2*b' ≤ 2*((1/3+t)*(1-(1/3+t)))*b) : a ≤ b - b'/4 + 32*(g*T) := by
  obtain ⟨t4, t5⟩ := abs_le.1 (ht.trans g1)
  have a4 : a ≤ 8*T := by
    have q4 : 1/4 ≤ (1-(1/3+t))^2 := by nlinarith only [t4, t5]
    have x1 := mul_le_mul_of_nonneg_right q4 ha
    have x2 : 0 ≤ (1/3+t)^2*b' := by positivity
    have x3 : 2*((1/3+t)*(1-(1/3+t))) ≤ 1 := by nlinarith only [sq_nonneg (2*(1/3+t)-1)]
    linarith only [mul_le_mul_of_nonneg_right x3 hb, x1, x2, e7, b2]
  have ta := err ht ha a4
  have tb := err ht hb b2
  have tc := err ht hb' b3
  have x1 : 0 ≤ t^2*a := by positivity
  have x2 : 0 ≤ t^2*b' := by positivity
  have x3 : 0 ≤ t^2*b := by positivity
  linarith only [e7, x1, x2, x3, ta.2, tb.2, tc.1, hG]

/-- The two linear consequences. -/
private lemma linear {A B a b b' h h' p q k g θ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hb' : 0 ≤ b')
    (hh : 0 ≤ h) (hh' : 0 ≤ h') (pq : p + q = 1) (hp : |p - 1/3| ≤ g) (g1 : g ≤ 1/100)
    (t0 : 0 ≤ θ) (t1 : θ ≤ 1) (big : 1 ≤ g * (A + B))
    (e1 : (1-k) * A ≤ 1/3 * (a + 2*(q*A) + 4) + 2/3 * (h + 3))
        (e2 : (1+k) * B ≤ 1/3 * (h' + 3) + 2/3 * (p*A + q*B + b + 4))
    (e3 : b + h ≤ (1+g) * (q*A + p*B)) (e4 : b' + h' ≤ (1+g) * (q*B + q*B)) (e5 : (1+θ) * (p*A) ≤ a)
        (e6 : (1+θ) * (q*B) ≤ b')
    (e7 : q^2*a + p^2*b' ≤ 2*(p*q)*b) :
    2/9*A + θ*A/9 - k*A ≤ B/9 - θ*B/9 + 60*(g*(A+B)) ∧ k*B - 2*(k*A) ≤ -(θ*B/3) + 60*(g*(A+B)) := by
  obtain rfl : q = 1 - p := by linarith only [pq]
  obtain ⟨t, rfl⟩ : ∃ t, p = 1/3 + t := ⟨p - 1/3, by ring⟩
  rw [add_sub_cancel_left] at hp
  have g0 : 0 ≤ g := (abs_nonneg t).trans hp
  have G0 : 0 ≤ g*(A+B) := by linarith only [big]
  obtain ⟨tA1, tA2⟩ := err (C := 1) (T := A+B) hp hA (by linarith only [hB])
  obtain ⟨tB1, tB2⟩ := err (C := 1) (T := A+B) hp hB (by linarith only [hA])
  have G1 : g*(A+B) ≤ (A+B)/100 := by linarith only [mul_le_mul_of_nonneg_right g1 (add_nonneg hA hB)]
  have s1 : (1-(1/3+t))*A + (1/3+t)*B ≤ 1*(A+B) := by linarith only [tA1, tB2, G1, hA, hB]
  have s2 : (1-(1/3+t))*B + (1-(1/3+t))*B ≤ 2*(A+B) := by linarith only [tB1, G1, hA, hB]
  have f2 := e3.trans (err' g0 s1)
  have f3 := e4.trans (err' g0 s2)
  have f1 := approx_limit ha hb hb' hp g1 G0 (by linarith only [f2, s1, G1, hh, hA, hB]) (by linarith only [f3, s2,
      G1, hh', hA, hB]) e7
  have f4 := err2 t0 t1 G0 (u := t*A) (by linarith only [tA1])
  have f5 := err2 t0 t1 G0 (u := -(t*B)) (by linarith only [tB2])
  have e5 : (1+θ)*A/3 + (1+θ)*(t*A) ≤ a := by linarith only [e5]
  have e6 : (1+θ)*(2/3*B) + (1+θ)*(-(t*B)) ≤ b' := by linarith only [e6]
  constructor
  · linarith only [e1, f1, f2, e5, e6, f4, f5, tA1, tA2, tB1, tB2, big]
  · linarith only [e1, e2, f1, f2, f3, e6, f5, tA1, tA2, tB1, tB2, big]

/-- The contradiction for a small power. -/
private lemma contra {A B k g θ γ C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 1 ≤ C) (hγ : γ = 1/(100000*C^2))
    (hg : g = γ^2)
    (h1 : -(γ/6) ≤ k) (h2 : k ≤ C*γ/3) (t0 : 0.69*γ ≤ θ) (big : 1 ≤ g*(A+B))
    (I : 2/9*A + θ*A/9 - k*A ≤ B/9 - θ*B/9 + 60*(g*(A+B)))
        (J : k*B - 2*(k*A) ≤ -(θ*B/3) + 60*(g*(A+B))) : False := by
  have γ0 : 0 < γ := by rw [hγ]; positivity
  have Cγ : C^2*γ = 1/100000 := by rw [hγ]; field_simp
  have γC : C*γ ≤ 1/100000 := by
    rw [← Cγ]; exact mul_le_mul_of_nonneg_right (by nlinarith) γ0.le
  have γ1 : γ ≤ 1/100000 := (le_mul_of_one_le_left γ0.le hC).trans γC
  have θA : 0 ≤ θ*A := mul_nonneg (by nlinarith) hA
  have θB : 0 ≤ θ*B := mul_nonneg (by nlinarith) hB
  have g1 : g ≤ γ/100000 := by rw [hg, sq]; linarith [mul_le_mul_of_nonneg_left γ1 γ0.le]
  have kA : k*A ≤ 1/300000*A := mul_le_mul_of_nonneg_right (by linarith) hA
  have gA : g*A ≤ γ/100000*A := mul_le_mul_of_nonneg_right g1 hA
  have gB : g*B ≤ γ/100000*B := mul_le_mul_of_nonneg_right g1 hB
  have γA : γ*A ≤ 1/100000*A := mul_le_mul_of_nonneg_right γ1 hA
  have γB : γ*B ≤ 1/100000*B := mul_le_mul_of_nonneg_right γ1 hB
  rw [mul_add] at big I J
  have AB : A ≤ B := by linarith
  have γAB : γ*A ≤ γ*B := mul_le_mul_of_nonneg_left AB γ0.le
  have T : 0.69*γ*B ≤ θ*B := mul_le_mul_of_nonneg_right t0 hB
  have p : 0 < γ*B := by
    have : 0 ≤ γ*B := mul_nonneg γ0.le hB
    linarith
  rcases le_total 0 k with hk | hk
  · have D : 2*A - B ≤ 9*(k*A) + 540*(g*A+g*B) := by linarith
    have k1 : k ≤ 1/300000 := by linarith
    have k2 : k*(2*A - B) ≤ k*(9*(k*A) + 540*(g*A+g*B)) := mul_le_mul_of_nonneg_left D hk
    have kk : k*k ≤ γ/900000 := by
      calc k*k ≤ (C*γ/3)*(C*γ/3) := mul_le_mul h2 h2 hk (by positivity)
        _ = C^2*γ*γ/9 := by ring
        _ = γ/900000 := by rw [Cγ]; ring
    have k3 : k*k*A ≤ γ/900000*A := mul_le_mul_of_nonneg_right kk hA
    have k4 : k*(g*A+g*B) ≤ 1/300000*(g*A+g*B) := mul_le_mul_of_nonneg_right k1 (by linarith)
    linarith
  · have : -k*B ≤ γ/6*B := mul_le_mul_of_nonneg_right (by linarith) hB
    have : k*A ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk hA
    linarith

/-- **A fixed law cannot almost escape.** -/
theorem no_large {c C : ℝ} {ν : Measure ℝ≥0∞} (h : Fixed c ν) (h1 : -(1/2) ≤ c) (h2 : c ≤ C) (hC : 1 ≤ C)
    {γ : ℝ}
    (hγ : γ = 1/(100000*C^2)) (hp : |(hi ν univ).toReal - 1/3| ≤ γ^2) :
    pw γ (hi ν) + pw γ (lo ν) < ENNReal.ofReal (1/γ^2) := by
  have pr := h.prob
  have γ0 : 0 < γ := by rw [hγ]; positivity
  have Cγ : C^2*γ = 1/100000 := by rw [hγ]; field_simp
  have γC : C*γ ≤ 1/100000 := by rw [← Cγ]; exact mul_le_mul_of_nonneg_right (by nlinarith) γ0.le
  have γ1 : γ ≤ 1/100000 := (le_mul_of_one_le_left γ0.le hC).trans γC
  have γ' : γ ≤ 1 := by linarith
  have cγ : |c| * γ ≤ 1/2 := by
    have : |c| ≤ C := abs_le.2 ⟨by linarith, h2⟩
    linarith [mul_le_mul_of_nonneg_right this γ0.le]
  obtain ⟨M1, M2⟩ := h.moment γ0 γ' cγ
  have fA : pw γ (hi ν) ≠ ∞ := ne_top_of_le_ne_top M1 (lintegral_mono' Measure.restrict_le_self le_rfl)
  have fB : pw γ (lo ν) ≠ ∞ := by
    refine ne_top_of_le_ne_top M2 ?_
    rw [pw, lo, lintegral_map (f := fun X : ℝ≥0∞ => X^γ) (by fun_prop) measurable_inv]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have mP : hi ν univ ≠ ∞ := measure_ne_top _ _
  have mQ : lo ν univ ≠ ∞ := measure_ne_top _ _
  have PQ := mass_split (ν := ν)
  have ne {m : Measure ℝ≥0∞} (a : ∀ᵐ X ∂m, 1 ≤ X) (b : m {∞} = 0) : ∀ᵐ X ∂m, X ≠ 0 ∧ X ≠ ∞ := by
    have b : ∀ᵐ X ∂m, X ≠ ∞ := by simpa [ae_iff] using b
    filter_upwards [a, b] with X x y using ⟨(zero_lt_one.trans_le x).ne', y⟩
  have n1 := ne (hi_ge (ν := ν)) (hi_top h.top)
  have n2 := ne (lo_ge (ν := ν)) (lo_top h.zero)
  obtain ⟨e1, e2⟩ := balance γ0 γ' h cγ
  have e3 := sum_par γ0 γ' n1 n2
  have e4 := sum_par γ0 γ' n2 n2
  have e5 := sum_same γ0 γ' n1
  have e6 := sum_same γ0 γ' n2
  obtain ⟨a1, a2⟩ := abs_le.1 hp
  have g2 : γ^2 ≤ 1/100 := by nlinarith
  have P0 : hi ν univ ≠ 0 := fun e => by rw [e, ENNReal.toReal_zero] at a1; linarith
  have Q0 : lo ν univ ≠ 0 := fun e => by rw [e, add_zero] at PQ; rw [PQ, ENNReal.toReal_one] at a2; linarith
  have e7 := negative ⟨γ0, by linarith⟩ (hi_top h.top) (lo_top h.zero) P0 Q0
  by_contra! big
  -- all quantities are finite: pass to real numbers
  have e8 := sum_par γ0 γ' n1 n1
  have fin {U V W : ℝ≥0∞} (h : U + V ≤ W) (hW : W ≠ ∞) : U ≠ ∞ ∧ V ≠ ∞ :=
      ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hW h)
  obtain ⟨f12, g12⟩ :=
      fin e3 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top mQ fA,
      ENNReal.mul_ne_top mP fB⟩))
  obtain ⟨f22, g22⟩ :=
      fin e4 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top mQ fB,
      ENNReal.mul_ne_top mQ fB⟩))
  obtain ⟨f11, -⟩ := fin e8
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top mP fA,
      ENNReal.mul_ne_top mP fA⟩))
  clear e8 M1 M2 n1 n2 P0 Q0 fin ne pr
  generalize pw γ (hi ν) = A at *
  generalize pw γ (lo ν) = B at *
  generalize ps γ (hi ν) (hi ν) = a at *
  generalize ps γ (hi ν) (lo ν) = b at *
  generalize ps γ (lo ν) (lo ν) = b' at *
  generalize ph γ (hi ν) (lo ν) = h' at *
  generalize ph γ (lo ν) (lo ν) = h'' at *
  generalize hi ν univ = P at *
  generalize lo ν univ = Q at *
  lift A to NNReal using fA
  lift B to NNReal using fB
  lift a to NNReal using f11
  lift b to NNReal using f12
  lift b' to NNReal using f22
  lift h' to NNReal using g12
  lift h'' to NNReal using g22
  lift P to NNReal using mP
  lift Q to NNReal using mQ
  have k1 : -(γ/6) ≤ c/3*γ := by linarith only [mul_le_mul_of_nonneg_right h1 γ0.le]
  have k2 : c/3*γ ≤ C*γ/3 := by linarith only [mul_le_mul_of_nonneg_right h2 γ0.le]
  have d1 : 0 < 1 - c/3*γ := by linarith only [k2, γC]
  have d2 : 0 < 1 + c/3*γ := by linarith only [k1, γ1]
  simp only [ENNReal.ofReal] at e1 e2 e3 e4 e5 e6 big
  norm_cast at e1 e2 e3 e4 e5 e6 e7 big PQ
  rw [← NNReal.coe_le_coe] at e1 e2 e3 e4 e5 e6 e7 big
  rw [← NNReal.coe_inj] at PQ
  have two : (0:ℝ) ≤ 2^γ := by positivity
  push_cast [Real.coe_toNNReal _ (one_div_pos.2 d1).le, Real.coe_toNNReal _ (one_div_pos.2 d2).le,
      Real.coe_toNNReal (1/3) (by norm_num),
    Real.coe_toNNReal (2/3) (by norm_num), Real.coe_toNNReal (1+γ^2) (by positivity), Real.coe_toNNReal _ two,
    Real.coe_toNNReal (1/γ^2) (by positivity)] at e1 e2 e3 e4 e5 e6 e7 big PQ
  rw [ENNReal.coe_toReal] at hp
  rw [one_div_mul_eq_div, le_div_iff₀ d1, mul_comm] at e1
  rw [one_div_mul_eq_div, le_div_iff₀ d2, mul_comm] at e2
  have G : 1 ≤ γ^2 * ((A:ℝ)+B) := by
    rw [div_le_iff₀ (by positivity)] at big; linarith only [big]
  have t0 : 0.69*γ ≤ 2^γ - 1 := by
    have l : (2:ℝ)^γ = Real.exp (Real.log 2 * γ) := Real.rpow_def_of_pos two_pos γ
    have := Real.add_one_le_exp (Real.log 2 * γ)
    rw [l]
    linarith only [this, mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le γ0.le, γ0]
  have t1 : (2:ℝ)^γ - 1 ≤ 1 := by
    have := Real.rpow_le_rpow_of_exponent_le one_le_two γ'
    rw [Real.rpow_one] at this
    linarith only [this]
  obtain ⟨I, J⟩ := linear (θ := 2^γ-1) (k := c/3*γ)
      (g := γ^2) A.coe_nonneg B.coe_nonneg a.coe_nonneg b.coe_nonneg b'.coe_nonneg
    h'.coe_nonneg h''.coe_nonneg PQ hp g2 (by linarith only [t0, γ0]) t1 G (by linarith only [e1])
        (by linarith only [e2]) e3 e4
    (by linarith only [e5]) (by linarith only [e6]) (by linarith only [e7])
  exact contra A.coe_nonneg B.coe_nonneg hC hγ rfl k1 k2 t0 G I J

end SparseLaw.Slightly
