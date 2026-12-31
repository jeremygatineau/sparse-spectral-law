module

public import SparseLaw.Slightly.MomentRel
public import SparseLaw.Slightly.Profile

@[expose] public section


/-! # The profile near zero

As x → 0 one has G(x) = x + (3/2) x² + O(x³) (`G_expansion`). Let h = m₁², and write m₂ = A h, m₃ = B m₁³,
m₄ = C m₁⁴. For x ≤ 1/10 the relations between the moments give bounds for A, B, C, then h ≤ x, and then A =
2 + O(h) and B = 6 + O(h). A second round gives

  A = 2 - 8h + O(h²),   x = 4h - 40h² + O(h³),   G = 4(h - A²h² + O(h³)) = 4h - 16h² + O(h³).

Eliminate h. -/
open Filter Topology Set Asymptotics
noncomputable section
namespace SparseLaw.Slightly

private lemma mb {u v U V : ℝ} (h : |u| ≤ U) (h' : |v| ≤ V) : |u*v| ≤ U*V := by
  rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)

set_option maxHeartbeats 600000 in
/-- The next substitution in the same moment inequalities. -/
private lemma cubicBound {x h A B C D g : ℝ} (x1 : x ≤ 1/10) (h0 : 0 < h)
    (a : |A| ≤ 5/2) (b : |B| ≤ 9) (c : |C| ≤ 43) (d0 : 0 ≤ D)
    (small : h ≤ 10/23*x) (hx : |x| ≤ 5*h)
    (b1 : |A-2| ≤ 36*h) (b2 : |B-6| ≤ 305*h) (b3 : |x-4*h| ≤ 117*h^2)
    (b4 : |A-2+8*h| ≤ 2738*h^2) (b6 : |x-4*h+40*h^2| ≤ 8118*h^3)
    (one : |x - 2*h*(A-A*B*h+B*C*h^2)| ≤ 2*D*C*h^4)
    (two : |(1-2*x)*A - 2 + 4*B*h - 6*C*A*h^2| ≤ 8*D*B*h^3)
    (three : |(2-3*x)*B - 6*A + 6*C*h| ≤ 12*D*A*h^2)
    (four : |(3-4*x)*C - 8*B - 6*A^2| ≤ 8*D*h)
    (five : (4-5*x)*D ≤ 10*C + 20*A*B)
    (flow : |g-h+A^2*h^2-B^2*h^3| ≤ C^2*h^4) :
    |4*g - x - 3/2*x^2 + 15/2*x^3| ≤ 32768*x^4 := by
  have d : |D| ≤ 252 := by
    rw [abs_of_nonneg d0]
    linarith only [five, (abs_le.mp c).2, (abs_le.mp (mb a b)).2,
      mul_le_mul_of_nonneg_right x1 d0]
  have H (k : ℕ) : |h^k| ≤ h^k := (abs_of_nonneg (pow_nonneg h0.le k)).le
  have m : |h| ≤ h := (abs_of_pos h0).le
  have p : |A+2| ≤ 9/2 := by
    obtain ⟨u,v⟩ := abs_le.mp a
    exact abs_le.mpr ⟨by linarith only [u], by linarith only [v]⟩
  have C1 : |C-24| ≤ 2100*h := by
    obtain ⟨u,v⟩ := abs_le.mp four
    obtain ⟨i,j⟩ := abs_le.mp (mb b1 p)
    obtain ⟨k,l⟩ := abs_le.mp b2
    obtain ⟨r,s⟩ := abs_le.mp (mb hx c)
    have z := (abs_le.mp (mb d m)).2
    apply abs_le.mpr
    constructor <;> linarith only [u,v,i,j,k,l,r,s,z,h0]
  have B1 : |B-6+60*h| ≤ 22000*h^2 := by
    obtain ⟨u,v⟩ := abs_le.mp three
    obtain ⟨i,j⟩ := abs_le.mp b4
    obtain ⟨k,l⟩ := abs_le.mp (mb b3 b)
    obtain ⟨r,s⟩ := abs_le.mp (mb m b2)
    obtain ⟨e,f⟩ := abs_le.mp (mb C1 m)
    have z := (abs_le.mp (mb (mb d a) (H 2))).2
    apply abs_le.mpr
    constructor <;> linarith only [u,v,i,j,k,l,r,s,e,f,z,sq_nonneg h]
  have A1 : |A-2+8*h-304*h^2| ≤ 210000*h^3 := by
    obtain ⟨u,v⟩ := abs_le.mp two
    obtain ⟨i,j⟩ := abs_le.mp (mb b6 a)
    obtain ⟨k,l⟩ := abs_le.mp (mb m b4)
    obtain ⟨r,s⟩ := abs_le.mp (mb (H 2) b1)
    obtain ⟨e,f⟩ := abs_le.mp (mb B1 m)
    obtain ⟨o,t⟩ := abs_le.mp (mb (mb C1 a) (H 2))
    have z := (abs_le.mp (mb (mb d b) (H 3))).2
    apply abs_le.mpr
    constructor <;> linarith only [u,v,i,j,k,l,r,s,e,f,o,t,z,pow_nonneg h0.le 3]
  have AB : |A*B-12+168*h| ≤ 72000*h^2 := by
    obtain ⟨u,v⟩ := abs_le.mp (mb b4 b)
    obtain ⟨i,j⟩ := abs_le.mp (mb m b2)
    obtain ⟨k,l⟩ := abs_le.mp B1
    apply abs_le.mpr
    constructor <;> linarith only [u,v,i,j,k,l,sq_nonneg h]
  have X : |x-4*h+40*h^2-1232*h^3| ≤ 640000*h^4 := by
    obtain ⟨u,v⟩ := abs_le.mp one
    obtain ⟨i,j⟩ := abs_le.mp (mb m A1)
    obtain ⟨k,l⟩ := abs_le.mp (mb (H 2) AB)
    obtain ⟨r,s⟩ := abs_le.mp (mb (H 3) (mb b C1))
    obtain ⟨e,f⟩ := abs_le.mp (mb (H 3) b2)
    have z := (abs_le.mp (mb (mb d c) (H 4))).2
    apply abs_le.mpr
    constructor <;> linarith only [u,v,i,j,k,l,r,s,e,f,z,pow_nonneg h0.le 4]
  have G : |4*g-4*h+16*h^2-272*h^3| ≤ 77000*h^4 := by
    obtain ⟨u,v⟩ := abs_le.mp flow
    obtain ⟨i,j⟩ := abs_le.mp (mb (H 2) (mb b4 p))
    obtain ⟨k,l⟩ := abs_le.mp (mb (H 3) b1)
    have s : |B+6| ≤ 15 := by
      obtain ⟨r,t⟩ := abs_le.mp b
      exact abs_le.mpr ⟨by linarith only [r], by linarith only [t]⟩
    obtain ⟨e,f⟩ := abs_le.mp (mb (H 3) (mb b2 s))
    have z := (abs_le.mp (mb (mb c c) (H 4))).2
    apply abs_le.mpr
    constructor <;> linarith only [u,v,i,j,k,l,e,f,z,pow_nonneg h0.le 4]
  have X2 : |x^2-16*h^2+320*h^3| ≤ 78000*h^4 := by
    obtain ⟨u,v⟩ := abs_le.mp (mb b6 hx)
    obtain ⟨i,j⟩ := abs_le.mp (mb b6 m)
    obtain ⟨k,l⟩ := abs_le.mp (mb (H 2) b3)
    apply abs_le.mpr
    constructor <;> linarith only [u,v,i,j,k,l,pow_nonneg h0.le 4]
  have X3 : |x^3-64*h^3| ≤ 7200*h^4 := by
    obtain ⟨u,v⟩ := abs_le.mp (mb b3 (mb hx hx))
    obtain ⟨i,j⟩ := abs_le.mp (mb b3 (mb hx m))
    obtain ⟨k,l⟩ := abs_le.mp (mb b3 (H 2))
    apply abs_le.mpr
    constructor <;> linarith only [u,v,i,j,k,l,pow_nonneg h0.le 4]
  obtain ⟨i,j⟩ := abs_le.mp G
  obtain ⟨k,l⟩ := abs_le.mp X
  obtain ⟨u,v⟩ := abs_le.mp X2
  obtain ⟨r,s⟩ := abs_le.mp X3
  apply abs_le.mpr
  constructor <;> linarith only [i,j,k,l,u,v,r,s,pow_le_pow_left₀ h0.le small 4,pow_nonneg h0.le 4]

set_option maxHeartbeats 400000 in
/-- The expansion with normalized moments. -/
private lemma expand {x h A B C D g : ℝ} (x1 : x ≤ 1/10) (h0 : 0 < h) (A1 : 1 ≤ A) (B0 : 0 ≤ B) (C0 : 0 ≤ C)
    (one : h*(A - A*B*h) ≤ x/2) (one' : x/2 ≤ h*(A - A*B*h + B*C*h^2)) (bound : x/2 ≤ h*A)
    (size : ∀ s,
        h*((2*s-s^2)*A - s^2*(A*B*h)) ≤ x/2)
    (two : 2 - 4*B*h ≤ (1-2*x)*A) (two' : (1-2*x)*A ≤ 2 - 4*B*h + 6*(C*A)*h^2) (two₀ : (1-2*x)*A ≤ 2)
    (three : 6*A - 6*C*h ≤ (2-3*x)*B) (three' : (2-3*x)*B ≤ 6*A) (four : (3-4*x)*C ≤ 8*B + 6*A^2)
    (flow : h - A^2*h^2 ≤ g) (flow' : g ≤ h - A^2*h^2 + B^2*h^3)
    (D0 : 0 ≤ D) (e1 : 2*h*(A-A*B*h+B*C*h^2)-2*D*C*h^4 ≤ x)
    (e2 : 2-4*B*h+6*C*A*h^2-8*D*B*h^3 ≤ (1-2*x)*A)
    (e3 : (2-3*x)*B ≤ 6*A-6*C*h+12*D*A*h^2)
    (e4 : 8*B+6*A^2-8*D*h ≤ (3-4*x)*C)
    (e5 : (4-5*x)*D ≤ 10*C + 20*A*B)
    (e0 : h-A^2*h^2+B^2*h^3-C^2*h^4 ≤ g) :
    |4*g - x - 3/2*x^2| ≤ 1000*x^3 ∧
      |4*g - x - 3/2*x^2 + 15/2*x^3| ≤ 32768*x^4 := by
  -- first bounds
  have A0 : 0 < A := by linarith
  have A2 : A ≤ 5/2 := by nlinarith
  have B2 : B ≤ 9 := by nlinarith
  have C2 : C ≤ 43 := by nlinarith
  -- The supporting line to the reciprocal at the biased mean.
  have q : 0 < 1 + B*h := by positivity
  have k : h*A/(1+B*h) ≤ x/2 := by
    refine le_trans (le_of_eq ?_) (size (1/(1+B*h)))
    field_simp
    ring
  rw [div_le_iff₀ q] at k
  have x0 : 0 < x := by
    by_contra! hn
    exact (mul_pos h0 A0).not_ge (k.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) q.le))
  have hx : h ≤ x := by
    nlinarith only [k, mul_le_mul_of_nonneg_right A1 h0.le,
      mul_le_mul (mul_le_mul x1 B2 B0 (by norm_num)) le_rfl h0.le (by norm_num), h0]
  have AB0 : 0 ≤ A*B := by positivity
  have AB2 : A*B ≤ 45/2 := by nlinarith
  have BC0 : 0 ≤ B*C := by positivity
  have BC2 : B*C ≤ 387 := by nlinarith
  have CA0 : 0 ≤ C*A := by positivity
  have CA2 : C*A ≤ 215/2 := by nlinarith
  have hx2 : x ≤ 5*h := by linarith [mul_le_mul_of_nonneg_left A2 h0.le]
  -- the terms of first order
  have b1 : |A - 2| ≤ 36*h := by
    have a1 := mul_le_mul hx2 A2 A0.le (by positivity)
    have a2 := mul_le_mul_of_nonneg_right B2 h0.le
    have a3 := mul_nonneg (h0.le.trans hx) A0.le
    exact abs_le.2 ⟨by linarith only [a1, a2, a3, two, two₀, h0, mul_nonneg B0 h0.le],
      by linarith only [a1, a2, a3, two, two₀, h0, mul_nonneg B0 h0.le]⟩
  have b2 : |B - 6| ≤ 305*h := by
    have a1 := mul_le_mul hx2 B2 B0 (by positivity)
    have a2 := mul_le_mul_of_nonneg_right C2 h0.le
    have a3 := mul_nonneg (h0.le.trans hx) B0
    obtain ⟨c1, c2⟩ := abs_le.1 b1
    exact abs_le.2 ⟨by linarith only [a1, a2, a3, c1, c2, three, three', h0, mul_nonneg C0 h0.le],
        by linarith only [a1, a2, a3, c1, c2, three, three', h0, mul_nonneg C0 h0.le]⟩
  have p2 := sq_nonneg h
  have p3 : 0 ≤ h^3 := by positivity
  have t1' := mul_le_mul_of_nonneg_right AB2 p2
  have t2 := mul_nonneg BC0 p3
  have t2' := mul_le_mul_of_nonneg_right BC2 p3
  have hh' : |h| ≤ h := (abs_of_pos h0).le
  have b3 : |x - 4*h| ≤ 117*h^2 := by
    obtain ⟨c1, c2⟩ := abs_le.1 (mb hh' b1)
    exact abs_le.2 ⟨by linarith only [c1, c2, one, bound, t1', p2], by linarith only [c1, c2,
        one, bound, t1', p2]⟩
  -- the terms of second order
  have A2' : |A| ≤ 5/2 := by rw [abs_of_pos A0]; exact A2
  have b4 : |A - 2 + 8*h| ≤ 2738*h^2 := by
    obtain ⟨c1, c2⟩ := abs_le.1 (mb b3 A2')
    obtain ⟨c3, c4⟩ := abs_le.1 (mb hh' b1)
    obtain ⟨c5, c6⟩ := abs_le.1 (mb hh' b2)
    have t3 := mul_nonneg CA0 p2
    have t3' := mul_le_mul_of_nonneg_right CA2 p2
    exact abs_le.2 ⟨by linarith only [c1, c2, c3, c4, c5, c6, t3, t3', two, two', p2], by linarith only [c1,
        c2, c3, c4, c5, c6, t3, t3', two, two', p2]⟩
  have b5 : |A*B - 12| ≤ 934*h := by
    have B2' : |B| ≤ 9 := by rwa [abs_of_nonneg B0]
    obtain ⟨c1, c2⟩ := abs_le.1 (mb B2' b1)
    obtain ⟨c3, c4⟩ := abs_le.1 b2
    exact abs_le.2 ⟨by linarith only [c1, c2, c3, c4, h0], by linarith only [c1, c2, c3, c4, h0]⟩
  have b6 : |x - 4*h + 40*h^2| ≤ 8118*h^3 := by
    obtain ⟨c1, c2⟩ := abs_le.1 (mb hh' b4)
    obtain ⟨c3, c4⟩ := abs_le.1 (mb (abs_of_nonneg p2).le b5)
    exact abs_le.2 ⟨by linarith only [c1, c2, c3, c4, one, one', t2, t2', p3], by linarith only [c1, c2, c3,
        c4, one, one', t2, t2', p3]⟩
  have b7 : |4*g - 4*h + 16*h^2| ≤ 972*h^3 := by
    have a1 : |A + 2| ≤ 9/2 := abs_le.2 ⟨by linarith only [A0], by linarith only [A2]⟩
    obtain ⟨c1, c2⟩ := abs_le.1 (mb (abs_of_nonneg p2).le (mb b1 a1))
    have a2 : B^2 ≤ 81 := by nlinarith only [B0, B2]
    have a3 := mul_le_mul_of_nonneg_right a2 p3
    have a4 := mul_nonneg (sq_nonneg B) p3
    exact abs_le.2 ⟨by linarith only [c1, c2, a3, a4, flow, flow', p3], by linarith only [c1, c2, a3, a4,
        flow, flow', p3]⟩
  have b8 : |(x - 4*h)*(x + 4*h)| ≤ 117*h^2*(9*h) :=
      mb b3 (abs_le.2 ⟨by linarith only [h0, hx], by linarith only [hx2]⟩)
  have error : |4*g - x - 3/2*x^2| ≤ 11000*h^3 := by
    obtain ⟨c1, c2⟩ := abs_le.1 b6
    obtain ⟨c3, c4⟩ := abs_le.1 b7
    obtain ⟨c5, c6⟩ := abs_le.1 b8
    apply abs_le.mpr
    constructor <;> linarith only [c1, c2, c3, c4, c5, c6, p3]
  -- Return to x using the sharper biased-mean estimate.
  have ba : B ≤ 18/5*A := by nlinarith only [three', A0, mul_le_mul_of_nonneg_right x1 B0]
  have low : 2 ≤ (1-2*x+72*h/5)*A := by linarith only [two, mul_le_mul_of_nonneg_right ba h0.le]
  have high : (2-18*x/5)*h*A ≤ x := by
    linarith only [k, mul_le_mul_of_nonneg_left ba (mul_pos x0 h0).le]
  have tight : (4-108*x/5)*h ≤ (1-2*x)*x := by
    linarith only [mul_le_mul_of_nonneg_left low
        (mul_nonneg (by linarith only [x1] : 0 ≤ 2-18*x/5) h0.le),
      mul_le_mul_of_nonneg_left high (by linarith only [x1, h0] : 0 ≤ 1-2*x+72*h/5)]
  have small : h ≤ 10/23*x := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 4-108*x/5)
    linarith only [tight, mul_le_mul_of_nonneg_right x1 x0.le]
  refine ⟨error.trans (by linarith only [pow_le_pow_left₀ h0.le small 3, p3]), ?_⟩
  refine cubicBound x1 h0 A2' (by rwa [abs_of_nonneg B0]) (by rwa [abs_of_nonneg C0]) D0
    small (by rwa [abs_of_pos x0]) b1 b2 b3 b4 b6 ?_ ?_ ?_ ?_ e5 ?_
  · rw [abs_of_nonpos (by linarith only [one'])]
    linarith only [e1]
  · rw [abs_of_nonpos (by linarith only [two'])]
    linarith only [e2]
  · rw [abs_of_nonneg (by linarith only [three])]
    linarith only [e3]
  · rw [abs_of_nonpos (by linarith only [four])]
    linarith only [e4]
  · rw [abs_of_nonpos (by linarith only [flow'])]
    linarith only [e0]

/-- No positive fixed law survives at x = 0. Thus the definition by the fixed
law agrees at the endpoint with the continuous extension. -/
theorem G_zero : G 0 = 0 := by
  have none : ¬ ∃ ν, Fixed (0-1) ν := by
    rintro ⟨ν, F⟩
    have R := F.rel (by norm_num)
    generalize mo ν 1 = a, mo ν 2 = b, mo ν 3 = c at R
    have a0 := R.pos
    have b0 := (pow_pos a0 2).trans_le R.jensen
    have c0 := R.nonneg₃
    have s := R.one_size (a/(a+c))
    rw [zero_mul, zero_div] at s
    have : a^2*b/(a+c) ≤ 0 := by
      refine le_trans (le_of_eq ?_) s
      field_simp
      ring
    exact (by positivity : 0 < a^2*b/(a+c)).not_ge this
  rw [G, fix, dite_eq_right none]
  simp

/-- The expansion with an explicit constant. -/
private lemma errors {x : ℝ} (hx : 0 ≤ x) (x1 : x ≤ 1/10) :
    |G x - x - 3/2*x^2| ≤ 1000*x^3 ∧
      |G x - x - 3/2*x^2 + 15/2*x^3| ≤ 32768*x^4 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [G_zero]
  have R := (fix_fixed hx).rel (by linarith)
  rw [G]
  generalize ∫ z, fl z.1 z.2 ∂(fix (x-1)).prod (fix (x-1)) = g at *
  generalize mo (fix (x-1)) 1 = a, mo (fix (x-1)) 2 = m₂, mo (fix (x-1)) 3 = m₃, mo (fix (x-1)) 4 = m₄,
    mo (fix (x-1)) 5 = m₅ at R
  have a0 := R.pos
  obtain ⟨A, rfl⟩ : ∃ A, m₂ = A*a^2 := ⟨m₂/a^2, by field_simp⟩
  obtain ⟨B, rfl⟩ : ∃ B, m₃ = B*a^3 := ⟨m₃/a^3, by field_simp⟩
  obtain ⟨C, rfl⟩ : ∃ C, m₄ = C*a^4 := ⟨m₄/a^4, by field_simp⟩
  obtain ⟨D, rfl⟩ : ∃ D, m₅ = D*a^5 := ⟨m₅/a^5, by field_simp⟩
  have c {u v : ℝ} (k : ℕ) (h : u*a^k ≤ v*a^k) : u ≤ v := le_of_mul_le_mul_right h (pow_pos a0 k)
  refine expand (h := a^2) (A := A) (B := B) (C := C) (D := D) x1 (by positivity) (c 2 ?_) (c 3 ?_) (c 4 ?_) (c 1 ?_)
      (c 1 ?_)
    (c 1 ?_) (fun s => c 1 ?_) (c 2 ?_) (c 2 ?_) (c 2 ?_) (c 3 ?_) (c 3 ?_) (c 4 ?_) ?_ ?_
    (c 5 ?_) (c 1 ?_) (c 2 ?_) (c 3 ?_) (c 4 ?_) (c 5 ?_) ?_
  · linarith [R.jensen]
  · linarith [R.nonneg₃]
  · linarith [R.nonneg₄]
  · linarith [R.one_lower]
  · linarith [R.one_upper]
  · linarith [R.one_bound]
  · linarith [R.one_size s]
  · linarith [R.two_lower]
  · linarith [R.two_upper]
  · linarith [R.two_size]
  · linarith [R.three_lower]
  · linarith [R.three_upper]
  · linarith [R.four]
  · linarith [R.flow_lower]
  · linarith [R.flow_upper]
  · linarith only [R.nonneg₅]
  · linarith only [R.one_next]
  · linarith only [R.two_next]
  · linarith only [R.three_next]
  · linarith only [R.four_lower]
  · linarith only [R.five]
  · linarith only [R.flow_next]

theorem G_near_zero {x : ℝ} (hx : 0 ≤ x) (x1 : x ≤ 1/10) :
    |G x - x - 3/2*x^2| ≤ 1000*x^3 :=
  (errors hx x1).1

/-- The cubic term from the critical law alone, without uniform radial expansions. -/
theorem G_cubic_error {x : ℝ} (hx : 0 ≤ x) (x1 : x ≤ 1/10) :
    |G x - x - 3/2*x^2 + 15/2*x^3| ≤ 32768*x^4 :=
  (errors hx x1).2

/-- **The profile near zero.** -/
theorem G_expansion : (fun x => G x - (x + 3/2*x^2)) =O[𝓝[>] 0] fun x => x^3 := by
  refine .of_bound 1000 ?_
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/10)] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hx.1.le 3), ← sub_sub]
  exact G_near_zero hx.1.le hx.2

end SparseLaw.Slightly
