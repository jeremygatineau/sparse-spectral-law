module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section


/-! # The inequality at a vertex

A vertex has three legs with inputs a, b, y. The outputs are o_a = y/(1+yb), o_b = y/(1+ya) and o_y = a+b.
The flow through a leg with input i and output o is p = io/(1+io). Then p_y = p_a + p_b < 1. Take two such
vertices, and let Δ be the difference of the two values. The inequality is

  Σ Δp (Δ log i - Δ log o) ≥ 0,

with equality only if the flows agree (`vertex`). With p_0 = 1 - p_a - p_b the left side is the sum of Δp Δ
log(p(1-p)) over p_a, p_b, p_0. So the inequality says that the gradient of Σ (p log p - (1-p) log(1-p)) is
monotone on the triangle p_a + p_b + p_0 = 1. This holds since the quadratic form Σ δ² (1-2p)/(p(1-p)) is
positive for δ_a + δ_b + δ_0 = 0 (`form_pos`). -/
open Set
noncomputable section
namespace SparseLaw.Slightly

/-- The derivative of log(p(1-p)). -/
private def g (p : ℝ) : ℝ := (1-2*p)/(p*(1-p))

variable {p q u v : ℝ}

/-- The case in which the third flow is at least one half. -/
private lemma form_big (hp : 0 < p) (hq : 0 < q) (h : p + q ≤ 1/2) (n : u ≠ 0 ∨ v ≠ 0) :
    0 < u^2*g p + v^2*g q + (u+v)^2*g (1-p-q) := by
  have a1 : 0 < 1 - 2*p := by linarith
  have a2 : 0 < 1 - 2*q := by linarith
  have a3 : 0 ≤ 1 - 2*(p+q) := by linarith
  have b1 : 0 < 1 - p := by linarith
  have b2 : 0 < 1 - q := by linarith
  have b3 : 0 < 1 - p - q := by linarith
  have A : 0 < g p := by unfold g; positivity
  have B : 0 < g q := by unfold g; positivity
  obtain ⟨D, hD⟩ : ∃ D, D = (1-2*(p+q))/((p+q)*(1-p-q)) := ⟨_, rfl⟩
  have e : g (1-p-q) = -D := by
    rw [hD, g, show 1 - (1-p-q) = p+q by ring, ← neg_div, mul_comm (1-p-q)]; congr 1; ring
  have D0 : 0 ≤ D := by rw [hD]; positivity
  have key : D*(g p + g q) < g p * g q := by
    rw [← sub_pos, hD, g, g]
    have : (1-2*p)/(p*(1-p))*((1-2*q)/(q*(1-q))) -
        (1-2*(p+q))/((p+q)*(1-p-q))*((1-2*p)/(p*(1-p))+(1-2*q)/(q*(1-q))) =
      2*(1-p-q)*p*q/(p*(1-p)*(q*(1-q))*((p+q)*(1-p-q))) := by field_simp; ring
    rw [this]; positivity
  have AD : D < g p := lt_of_mul_lt_mul_right (by nlinarith [mul_nonneg D0 A.le]) B.le
  rw [e]
  have id : (g p - D)*(u^2*g p + v^2*g q + (u+v)^2*(-D)) = ((g p - D)*u - D*v)^2 +
      (g p * g q - D*(g p + g q))*v^2 := by ring
  refine pos_of_mul_pos_right (a := g p - D) ?_ (by linarith)
  rw [id]
  by_cases hv : v = 0
  · have hu : u ≠ 0 := n.resolve_right (not_not.2 hv)
    have : (g p - D)*u ≠ 0 := mul_ne_zero (by linarith) hu
    rw [hv, mul_zero, sub_zero]; positivity
  · have : 0 < g p * g q - D*(g p + g q) := by linarith
    positivity

/-- **The quadratic form is positive.** -/
private lemma form_pos (hp : 0 < p) (hq : 0 < q) (h : p + q < 1) (n : u ≠ 0 ∨ v ≠ 0) :
    0 < u^2*g p + v^2*g q + (u+v)^2*g (1-p-q) := by
  rcases le_total (p+q) (1/2) with h0 | h0
  · exact form_big hp hq h0 n
  rcases le_or_gt (1/2) p with h1 | h1
  · have := form_big (p := q) (q := 1-p-q) (u := v) (v := -(u+v)) hq (by linarith) (by linarith) (by
      by_contra! c; obtain ⟨c1, c2⟩ := c; simp_all)
    rw [show 1 - q - (1-p-q) = p by ring] at this
    linarith [this, show (v + -(u+v))^2 = u^2 by ring, show (-(u+v))^2 = (u+v)^2 by ring,
      congrArg (· * g p) (show (v + -(u+v))^2 = u^2 by ring), congrArg (· * g (1-p-q))
          (show (-(u+v))^2 = (u+v)^2 by ring)]
  rcases le_or_gt (1/2) q with h2 | h2
  · have := form_big (p := p) (q := 1-p-q) (u := u) (v := -(u+v)) hp (by linarith) (by linarith) (by
      by_contra! c; obtain ⟨c1, c2⟩ := c; simp_all)
    rw [show 1 - p - (1-p-q) = q by ring] at this
    linarith [congrArg (· * g q) (show (u + -(u+v))^2 = v^2 by ring),
        congrArg (· * g (1-p-q)) (show (-(u+v))^2 = (u+v)^2 by ring)]
  have P {r : ℝ} (r0 : 0 < r) (r1 : r < 1/2) : 0 < g r := by
    have a : 0 < 1 - 2*r := by linarith
    have b : 0 < 1 - r := by linarith
    unfold g; positivity
  have A := P hp h1
  have B := P hq h2
  have C : 0 ≤ g (1-p-q) := by
    have a : 0 ≤ 1 - 2*(1-p-q) := by linarith
    have b : 0 < 1 - (1-p-q) := by linarith
    have c : 0 < 1-p-q := by linarith
    unfold g; positivity
  rcases n with n | n <;> positivity

/-- log(p(1-p)). -/
def slope (p : ℝ) : ℝ := Real.log (p*(1-p))

private lemma slope_line {r k s : ℝ} (h0 : 0 < r + s*k) (h1 : r + s*k < 1) :
    HasDerivAt (fun s => slope (r + s*k)) (g (r + s*k)*k) s := by
  have e : 0 < 1 - (r + s*k) := by linarith
  have l : HasDerivAt (fun s => r + s*k) k s := by
    have := ((hasDerivAt_id' s).mul_const k).const_add r
    rwa [one_mul] at this
  have d := (l.mul (l.const_sub 1)).log (mul_pos h0 e).ne'
  refine d.congr_deriv ?_
  simp only [g, Pi.mul_apply]
  field_simp; ring

/-- **Strict monotonicity on the triangle.** -/
theorem slope_mono {p' q' : ℝ} (hp : 0 < p) (hq : 0 < q) (h : p + q < 1) (hp' : 0 < p') (hq' : 0 < q')
    (h' : p' + q' < 1)
    (n : p ≠ p' ∨ q ≠ q') : 0 < (p-p')*(slope p - slope p') + (q-q')*(slope q - slope q') +
      ((1-p-q) - (1-p'-q'))*(slope (1-p-q) - slope (1-p'-q')) := by
  have pos {a b s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ha : 0 < a) (hb : 0 < b) : 0 < b + s*(a-b) := by
    obtain ⟨s0, s1⟩ := hs
    rcases eq_or_lt_of_le s0 with rfl | s0
    · linarith
    · nlinarith [mul_pos s0 ha, mul_nonneg (sub_nonneg.2 s1) hb.le]
  let F : ℝ → ℝ := fun s => (p-p')*slope (p' + s*(p-p')) + (q-q')*slope (q' + s*(q-q')) +
    ((1-p-q)-(1-p'-q'))*slope ((1-p'-q') + s*((1-p-q)-(1-p'-q')))
  have dF {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt F
      ((p-p')^2*g (p' + s*(p-p')) + (q-q')^2*g (q' + s*(q-q')) +
      ((p-p')+(q-q'))^2*g (1 - (p' + s*(p-p')) - (q' + s*(q-q')))) s := by
    have a := pos hs hp hp'
    have b := pos hs hq hq'
    have c := pos (a := 1-p-q) (b := 1-p'-q') hs (by linarith) (by linarith)
    have e : 1 - (p' + s*(p-p')) - (q' + s*(q-q')) = (1-p'-q') + s*((1-p-q)-(1-p'-q')) := by ring
    have d1 := slope_line a (by linarith)
    have d2 := slope_line b (by linarith)
    have d3 := slope_line c (by linarith)
    rw [e]
    exact (((d1.const_mul (p-p')).add (d2.const_mul (q-q'))).add
      (d3.const_mul ((1-p-q)-(1-p'-q')))).congr_deriv (by ring)
  have M : StrictMonoOn F (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (fun s hs => (dF hs).continuousAt.continuousWithinAt) fun s hs => ?_
    have hs := interior_subset hs
    rw [(dF hs).deriv]
    have c := pos (a := 1-p-q) (b := 1-p'-q') hs (by linarith) (by linarith)
    exact form_pos (pos hs hp hp') (pos hs hq hq') (by linarith) (n.imp sub_ne_zero.2 sub_ne_zero.2)
  have := M (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
  simp only [F, zero_mul, add_zero, one_mul, add_sub_cancel] at this
  linarith

/-- The flow through a leg. -/
def flow (i o : ℝ) : ℝ := i*o/(1+i*o)

/-- **The inequality at a vertex**, with the case of equality. -/
theorem vertex {a b y a' b' y' : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) (ha' : 0 < a') (hb' : 0 < b')
    (hy' : 0 < y') :
    let D := (flow a (y/(1+y*b)) - flow a' (y'/(1+y'*b'))) *
        ((Real.log a - Real.log a') - (Real.log (y/(1+y*b)) - Real.log (y'/(1+y'*b')))) +
      (flow b (y/(1+y*a)) - flow b' (y'/(1+y'*a'))) *
        ((Real.log b - Real.log b') - (Real.log (y/(1+y*a)) - Real.log (y'/(1+y'*a')))) +
      (flow y (a+b) - flow y' (a'+b')) * ((Real.log y - Real.log y') - (Real.log (a+b) - Real.log (a'+b')))
    0 ≤ D ∧ (D = 0 → a*y = a'*y' ∧ b*y = b'*y') := by
  intro D
  -- the flows in terms of the inputs
  have F {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) : flow a (y/(1+y*b)) = a*y/(1+y*(a+b)) := by
    unfold flow; field_simp; ring
  have F0 {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) : flow y (a+b) = a*y/(1+y*(a+b)) +
      b*y/(1+y*(a+b)) := by
    unfold flow; field_simp
  have G {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) : 0 < a*y/(1+y*(a+b)) ∧ 0 < b*y/(1+y*(a+b)) ∧
      1 - a*y/(1+y*(a+b)) - b*y/(1+y*(a+b)) = 1/(1+y*(a+b)) :=
          ⟨by positivity, by positivity, by field_simp; ring⟩
  -- the logarithms
  have L {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) : slope (a*y/(1+y*(a+b))) - slope
      (1/(1+y*(a+b))) =
      Real.log a - Real.log (y/(1+y*b)) + (Real.log y - Real.log (a+b)) := by
    have T : 0 < 1 + y*(a+b) := by positivity
    have e1 : a*y/(1+y*(a+b))*(1 - a*y/(1+y*(a+b))) = a*y*(1+y*b)/(1+y*(a+b))^2 := by field_simp; ring
    have e2 : 1/(1+y*(a+b))*(1 - 1/(1+y*(a+b))) = y*(a+b)/(1+y*(a+b))^2 := by field_simp; ring
    rw [slope, slope, e1, e2, Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
    ring
  obtain ⟨g1, g2, g3⟩ := G ha hb hy
  obtain ⟨g1', g2', g3'⟩ := G ha' hb' hy'
  have l1 := L ha hb hy
  have l1' := L ha' hb' hy'
  have l2 := L hb ha hy
  have l2' := L hb' ha' hy'
  rw [add_comm b a] at l2
  rw [add_comm b' a'] at l2'
  have f2 := F hb ha hy
  have f2' := F hb' ha' hy'
  rw [add_comm b a] at f2
  rw [add_comm b' a'] at f2'
  have T : 0 < 1/(1+y*(a+b)) := by positivity
  have T' : 0 < 1/(1+y'*(a'+b')) := by positivity
  have E : D = (a*y/(1+y*(a+b)) - a'*y'/(1+y'*(a'+b')))*(slope (a*y/(1+y*(a+b))) -
      slope (a'*y'/(1+y'*(a'+b')))) +
      (b*y/(1+y*(a+b)) - b'*y'/(1+y'*(a'+b')))*(slope (b*y/(1+y*(a+b))) - slope (b'*y'/(1+y'*(a'+b')))) +
      ((1 - a*y/(1+y*(a+b)) - b*y/(1+y*(a+b))) - (1 - a'*y'/(1+y'*(a'+b')) - b'*y'/(1+y'*(a'+b'))))*
        (slope (1 - a*y/(1+y*(a+b)) - b*y/(1+y*(a+b))) - slope (1 - a'*y'/(1+y'*(a'+b')) -
            b'*y'/(1+y'*(a'+b')))) := by
    simp only [D, F ha hb hy, F ha' hb' hy', f2, f2', F0 ha hb hy, F0 ha' hb' hy']
    rw [g3, g3']
    linear_combination (-(a*y/(1+y*(a+b)) - a'*y'/(1+y'*(a'+b'))))*(l1 - l1') -
      (b*y/(1+y*(a+b)) - b'*y'/(1+y'*(a'+b')))*(l2 - l2') +
      (slope (1/(1+y*(a+b))) - slope (1/(1+y'*(a'+b'))))*(g3 - g3')
  by_cases n : a*y/(1+y*(a+b)) = a'*y'/(1+y'*(a'+b')) ∧ b*y/(1+y*(a+b)) = b'*y'/(1+y'*(a'+b'))
  · refine ⟨by rw [E, n.1, n.2]; simp, fun _ => ?_⟩
    have t : 1/(1+y*(a+b)) = 1/(1+y'*(a'+b')) := by rw [← g3, ← g3', n.1, n.2]
    obtain ⟨n1, n2⟩ := n
    rw [div_eq_mul_one_div, div_eq_mul_one_div (a'*y'), t] at n1
    rw [div_eq_mul_one_div, div_eq_mul_one_div (b'*y'), t] at n2
    exact ⟨mul_right_cancel₀ T'.ne' n1, mul_right_cancel₀ T'.ne' n2⟩
  · have := slope_mono g1 g2 (by linarith) g1' g2' (by linarith) (not_and_or.1 n)
    rw [← E] at this
    exact ⟨this.le, fun h => absurd h this.ne'⟩

end SparseLaw.Slightly
