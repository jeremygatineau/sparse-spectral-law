module

public import SparseLaw.Slope.LogTests
public import SparseLaw.Slope.Squared
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Differentiating a distinguished mark in a bounded C¹ test -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert

section
variable {d q S U : ℝ} (hd : 0 < d) (hq : 0 < q) (hs : 0 ≤ S) (hu : 0 ≤ U)

include hd hq hs hu in
theorem coefficient_derivatives (u : ℝ) :
    let a := same d q 1 S U (exp u)
    let b := cross d q 1 S U (exp u)
    HasDerivAt (fun v => same d q 1 S U (exp v)) (a*(1-a-2*b)) u ∧
    HasDerivAt (fun v => cross d q 1 S U (exp v)) (b*(1-b)) u := by
  have dv : HasDerivAt (fun v => V d S (exp v)) (exp u/d) u :=
    ((Real.hasDerivAt_exp u).div_const d).const_add S
  have dq : HasDerivAt (fun v => Q d q 1 S U (exp v)) (1*U*(exp u/d)) u :=
    (dv.const_mul (1*U)).const_add q
  have v0 : 0 < V d S (exp u) := by unfold V; positivity
  have q0 : 0 < Q d q 1 S U (exp u) := by unfold Q; positivity
  refine ⟨(((Real.hasDerivAt_exp u).const_mul q).div ((dv.const_mul d).mul dq)
    (mul_pos (mul_pos hd v0) q0).ne').congr_deriv ?_, ((((Real.hasDerivAt_exp u).const_mul 1).mul_const U).div
      (dq.const_mul d) (by positivity)).congr_deriv ?_⟩
  all_goals
    simp only [Pi.mul_apply,same,cross,Q]
    field_simp
  ring

end

/-- A price and a law of the two residual sums. The reference b determines
the divisor and the harmonic weight. There is no independence or fixed
law hypothesis on a perturbed pair. -/
structure Probe (base : Base) where
  q : ℝ
  hq : 0 < q
  pair : Measure (ℝ × ℝ)
  prob : IsProbabilityMeasure pair
  nn : ∀ᵐ z ∂pair, 0 ≤ z.1 ∧ 0 ≤ z.2

attribute [instance] Probe.prob

def Base.probe (b : Base) : Probe b := ⟨b.q,b.hq,b.pair,inferInstance,b.nn⟩

namespace Probe
variable {base : Base} (b : Probe base)
abbrev d (_ : Probe base) := base.d
lemma dp (b : Probe base) : 0 < (b.d:ℝ) := base.dp
def plus (t : ℝ) (z : ℝ × ℝ) := (A b.d b.q 1 z.1 z.2 t,(1:ℝ))
def minus (t : ℝ) (z : ℝ × ℝ) := (B b.d b.q 1 z.1 z.2 t,(-1:ℝ))
lemma mp (t : ℝ) : Measurable (b.plus t) := by unfold plus A Q V; fun_prop
lemma mm (t : ℝ) : Measurable (b.minus t) := by unfold minus B Q V; fun_prop

variable {z : ℝ × ℝ} {t : ℝ}

def c (t : ℝ) (z : ℝ × ℝ) := same b.d b.q 1 z.1 z.2 t
def r (t : ℝ) (z : ℝ × ℝ) := cross b.d b.q 1 z.1 z.2 t
def x (t : ℝ) (z : ℝ × ℝ) := Real.log (b.plus t z).1
def y (t : ℝ) (z : ℝ × ℝ) := Real.log (b.minus t z).1

def test (f : Test) (t : ℝ) (z : ℝ × ℝ) :=
  b.d * (b.c t z*f (b.x t z) - b.r t z*f (b.y t z))

def dx (f : C1) (t : ℝ) (z : ℝ × ℝ) :=
  b.d * (b.c t z * ((1-b.c t z-2*b.r t z)*f.val (b.x t z) + b.c t z*f.slope (b.x t z)) +
    b.r t z * ((b.r t z-1)*f.val (b.y t z) + b.r t z*f.slope (b.y t z)))

lemma weight (ht : 0 < t) (hz : 0 ≤ z.1 ∧ 0 ≤ z.2) :
    0 ≤ b.c t z ∧ 0 ≤ b.r t z ∧ b.c t z + b.r t z ≤ 1 := by
  obtain ⟨l,r,e,k⟩ := weights b.dp b.hq zero_le_one hz.1 hz.2 ht
  exact ⟨l.le,r,e.trans_le k⟩

lemma test_deriv (f : C1) (u : ℝ) (hz : 0 ≤ z.1 ∧ 0 ≤ z.2) :
    HasDerivAt (fun v => b.test f.val (exp v) z) (b.dx f (exp u) z) u := by
  obtain ⟨dc,dr⟩ := coefficient_derivatives b.dp b.hq hz.1 hz.2 u
  obtain ⟨a,j,_⟩ := log_derivatives b.dp b.hq zero_le_one hz.1 hz.2 u one_pos
  simp only [one_mul] at a j
  refine (((dc.mul ((f.deriv _).comp u a)).sub
    (dr.mul ((f.deriv _).comp u j))).const_mul (b.d:ℝ)).congr_deriv ?_
  simp only [dx,c,r,x,y,plus,minus,Function.comp_apply]
  ring

lemma test_bound (f : Test) (ht : 0 < t) (hz : 0 ≤ z.1 ∧ 0 ≤ z.2) :
    |b.test f t z| ≤ b.d * ‖f‖ := by
  obtain ⟨i,j,l⟩ := b.weight ht hz
  rw [test,abs_mul,abs_of_nonneg b.d.coe_nonneg]
  apply mul_le_mul_of_nonneg_left _ b.d.coe_nonneg
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg i,abs_of_nonneg j]
  exact (add_le_add (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) i)
    (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) j)).trans
      (by rw [← add_mul]; exact mul_le_of_le_one_left (norm_nonneg _) l)

lemma dx_bound (f : C1) (ht : 0 < t) (hz : 0 ≤ z.1 ∧ 0 ≤ z.2) :
    |b.dx f t z| ≤ b.d*‖f.val‖ + (b.d*b.c t z^2 * |f.slope (b.x t z)| +
      b.d*b.r t z^2 * |f.slope (b.y t z)|) := by
  obtain ⟨i,j,l⟩ := b.weight ht hz
  have P (w a : ℝ) (h : |w| ≤ 1) : |w*f.val a| ≤ ‖f.val‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans (f.val.norm_coe_le_norm _)
  have a := P (1-b.c t z-2*b.r t z) (b.x t z) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have e := P (b.r t z-1) (b.y t z) (abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [dx,abs_mul,abs_of_nonneg b.d.coe_nonneg]
  have h (w v u : ℝ) (w0 : 0 ≤ w) (v0 : |v| ≤ ‖f.val‖) :
      |w*(v+w*u)| ≤ w*(‖f.val‖+w*|u|) := by
    rw [abs_mul,abs_of_nonneg w0]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add v0 (by rw [abs_mul,abs_of_nonneg w0]))) w0
  have E := (abs_add_le _ _).trans (add_le_add (h _ ( _*f.val (b.x t z)) (f.slope (b.x t z)) i a)
    (h _ (_*f.val (b.y t z)) (f.slope (b.y t z)) j e))
  refine (mul_le_mul_of_nonneg_left E b.d.coe_nonneg).trans ?_
  linarith only [mul_le_mul_of_nonneg_left l (mul_nonneg b.d.coe_nonneg (norm_nonneg f.val))]

lemma dx_norm (f : C1) (ht : 0 < t) (hz : 0 ≤ z.1 ∧ 0 ≤ z.2) :
    |b.dx f t z| ≤ 2*b.d*‖f‖ := by
  obtain ⟨i,j,l⟩ := b.weight ht hz
  refine (b.dx_bound f ht hz).trans ?_
  have d := b.dp
  have h (u : ℝ) : |f.slope u| ≤ ‖f‖ := (f.slope.norm_coe_le_norm u).trans f.slope_le
  have e : b.c t z^2 + b.r t z^2 ≤ 1 := by nlinarith [mul_nonneg i j]
  linarith only [mul_le_mul_of_nonneg_left e (mul_nonneg d.le (norm_nonneg f)),
    mul_le_mul_of_nonneg_left f.val_le d.le,
    mul_le_mul_of_nonneg_left (h (b.x t z)) (mul_nonneg d.le (sq_nonneg (b.c t z))),
    mul_le_mul_of_nonneg_left (h (b.y t z)) (mul_nonneg d.le (sq_nonneg (b.r t z)))]

end Probe
end SparseLaw.Slope.LogInsert
