module

public import SparseLaw.Slightly.Equation
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.Independence.Integration

@[expose] public section


/-! # Bounds for the law of one message near d = 1

Let g = min(d, 1/q) - 1. At d = 1 + ε and q = 1 - ε x this is at least ε min(1, x). A message is large only
with probability of order ε:

* `lap_upper`: a = E[1 - exp(-s X)] satisfies a + a²/2 ≤ s η/q + max(d, 1/q) a, so a = O(ε) for small η;
* `mass_lower`: E[X/(1 + X)] ≥ g/120, if η is small compared with g.

The lower bound is the inequality g m ≤ C m² for the mean m of X/(1 + X): a small solution would have to
grow. The third fact is the identity E[V R] = (1 - q) E X + η for R = U X (`first_moment`). -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly
open Stationary PoissonMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℝ≥0} {q η s t : ℝ} {p : Inputs Ω}

/-- E[X/(X + t)]. -/
def sti (μ : Measure Ω) (X : Ω → ℝ) (t : ℝ) : ℝ := ∫ i, X i/(X i + t) ∂μ

/-! ### Elementary properties of the transforms -/
section
variable [IsProbabilityMeasure μ] {X : Ω → ℝ} (mX : AEMeasurable X μ) (hX : ∀ᵐ i ∂μ, 0 ≤ X i)
include mX hX

lemma lap_int (hs : 0 ≤ s) : Integrable (fun i => 1 - Real.exp (-(s * X i))) μ := by
  refine .of_bound (by fun_prop) 1 (hX.mono fun i hi => ?_)
  have : 0 ≤ s * X i := mul_nonneg hs hi
  rw [Real.norm_of_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))]
  linarith [Real.exp_pos (-(s * X i))]

lemma sti_int (ht : 0 < t) : Integrable (fun i => X i/(X i + t)) μ := by
  refine .of_bound (mX.div (mX.add_const t)).aestronglyMeasurable 1 (hX.mono fun i hi => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by linarith) (by positivity)

omit mX [IsProbabilityMeasure μ] in
lemma lap_nonneg (hs : 0 ≤ s) : 0 ≤ lap μ X s :=
  integral_nonneg_of_ae
      (hX.mono fun _ hi => sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hs hi))))

lemma lap_eq (hs : 0 ≤ s) : lap μ X s = 1 - ∫ i, Real.exp (-(s * X i)) ∂μ := by
  have : Integrable (fun i => Real.exp (-(s * X i))) μ := by
    simpa [Pi.sub_def] using (integrable_const (1:ℝ)).sub (lap_int mX hX hs)
  rw [lap, integral_sub (integrable_const _) this]; simp

/-- The transform a is concave with a(0) = 0. -/
lemma lap_scale (hs : 0 ≤ s) {k : ℝ} (hk : 0 ≤ k) : lap μ X (k*s) ≤ max 1 k * lap μ X s := by
  rw [lap, lap, ← integral_const_mul]
  refine integral_mono_ae (lap_int mX hX (by positivity)) ((lap_int mX hX hs).const_mul _)
      (hX.mono fun i hi => ?_)
  have y : 0 ≤ s * X i := mul_nonneg hs hi
  have l : 0 ≤ 1 - Real.exp (-(s * X i)) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  change 1 - Real.exp (-(k*s*X i)) ≤ _ * (1 - _)
  rcases le_total k 1 with h | h
  · rw [max_eq_left h, one_mul]
    exact sub_le_sub_left (Real.exp_le_exp.2 (by nlinarith)) _
  · rw [max_eq_right h]
    have B := one_add_mul_self_le_rpow_one_add (s := Real.exp (-(s * X i)) - 1)
        (by linarith [Real.exp_pos (-(s * X i))]) h
    rw [add_sub_cancel, ← Real.exp_mul, show -(s * X i) * k = -(k*s*X i) by ring] at B
    linarith

/-- The transform a is bounded by the mean of X/(1 + X). -/
lemma lap_le_sti (hs : 0 ≤ s) : lap μ X s ≤ (1+s) * sti μ X 1 := by
  rw [lap, sti, ← integral_const_mul]
  refine integral_mono_ae (lap_int mX hX hs) ((sti_int mX hX one_pos).const_mul _) (hX.mono fun i hi => ?_)
  change 1 - Real.exp (-(s * X i)) ≤ (1+s) * (X i/(X i+1))
  have a := Real.one_sub_le_exp_neg (s * X i)
  have b := Real.exp_pos (-(s * X i))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  rcases le_total (s * X i) 1 with h | h
  · nlinarith [mul_nonneg hs hi]
  · nlinarith [mul_nonneg hs hi]

/-- The mean of X/(X + t) is a mean of a over an exponential variable. -/
lemma expo_lap (ht : 0 < t) : ∫ s, lap μ X (s/t) ∂expo = sti μ X t := by
  have Z : ∀ᵐ i ∂μ, 0 ≤ X i/t := hX.mono fun i hi => by positivity
  have F := expo_fubini (mX.div_const t) Z
  have i1 : Integrable (fun i => 1/(1 + X i/t)) μ := by
    refine .of_bound (aemeasurable_const.div (aemeasurable_const.add (mX.div_const t))).aestronglyMeasurable 1
      (Z.mono fun i hi => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have i2 : Integrable (fun s => ∫ i, Real.exp (-(s * (X i/t))) ∂μ) expo := by
    by_contra c
    have o := integral_undef c
    rw [F] at o
    have pos : 0 < ∫ i, 1/(1 + X i/t) ∂μ := by
      refine integral_pos_iff_support_of_nonneg_ae
          (Z.mono fun i hi => by simp only [Pi.zero_apply]; positivity) i1 |>.2 ?_
      refine lt_of_lt_of_le (by simp : (0:ENNReal) < μ Set.univ) (measure_mono_ae (Z.mono fun i hi _ => ?_))
      change 1/(1 + X i/t) ≠ 0
      positivity
    exact pos.ne' o
  have e : ∫ s, lap μ X (s/t) ∂expo = ∫ s, (1 - ∫ i, Real.exp (-(s * (X i/t))) ∂μ) ∂expo := by
    refine integral_congr_ae (expo_pos.mono fun s hs => ?_)
    simp only
    rw [lap_eq mX hX (by positivity)]
    exact congrArg _ (integral_congr_ae (.of_forall fun i => congrArg Real.exp (by ring)))
  rw [e, integral_sub (integrable_const _) i2, F, sti]
  rw [show ∫ _, (1:ℝ) ∂expo = ∫ _, (1:ℝ) ∂μ by simp, ← integral_sub (integrable_const _) i1]
  refine integral_congr_ae (hX.mono fun i hi => ?_)
  have : 0 < X i + t := by linarith [show 0 ≤ X i from hi]
  have : 0 < 1 + X i/t := by have : 0 ≤ X i := hi; positivity
  field_simp
  ring

end

/-! ### Bounds for a stationary message -/
variable [IsProbabilityMeasure μ] (h : Law μ d q η p)
include h

omit [IsProbabilityMeasure μ] in
private lemma meas : AEMeasurable (p.X q) μ := (h.children 0).aemeasurable_snd

omit [IsProbabilityMeasure μ] in
private lemma input_nonneg (he : 0 < η) : ∀ᵐ i ∂μ, 0 ≤ p.V i := (h.positive he).mono fun _ k => k.2.le

lemma lap_input (hd : 0 < (d:ℝ)) (he : 0 < η) (hs : 0 ≤ s) :
    lap μ p.V s = 1 - Real.exp (-(s*η + d * lap μ (p.X q) (s/d))) := by
  rw [lap_eq h.copies.aemeasurable_snd (input_nonneg h he) hs, laplace_input h hd he hs]

/-- **The upper bound.** Since X ≤ V/q, a message has the size of an input, up to the factor max(d, 1/q). -/
theorem lap_upper (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) (hs : 0 ≤ s) :
    lap μ (p.X q) s + lap μ (p.X q) s^2/2 ≤ s/q*η + max (d:ℝ) (1/q) * lap μ (p.X q) s := by
  have nn := h.nonneg
  have mX := meas h
  set a := lap μ (p.X q) s with ha
  have a0 : 0 ≤ a := lap_nonneg nn hs
  have sq : 0 ≤ s/q := by positivity
  have le : a ≤ lap μ p.V (s/q) := by
    refine integral_mono_ae (lap_int mX nn hs) (lap_int h.copies.aemeasurable_snd (input_nonneg h he) sq) ?_
    filter_upwards [h.positive he] with i ⟨u, v⟩
    refine sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg ?_)) _
    rw [div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hs
    exact div_le_div_of_nonneg_left v.le hq (le_add_of_nonneg_right (by positivity))
  rw [lap_input h hd he sq] at le
  have sc : (d:ℝ) * lap μ (p.X q) (s/q/d) ≤ max (d:ℝ) (1/q) * a := by
    have := mul_le_mul_of_nonneg_left (lap_scale mX nn hs (k := 1/(q*d)) (by positivity)) hd.le
    rw [← mul_assoc, mul_max_of_nonneg _ _ hd.le, mul_one] at this
    convert this using 3 <;> field_simp
  have y := Real.exp_le_exp.2 (neg_le_neg (add_le_add_right sc (s/q*η)))
  have p1 : 0 < 1 - a := by linarith [Real.exp_pos (-(s/q*η + max (d:ℝ) (1/q) * a))]
  have L := Real.log_le_log (Real.exp_pos _) (by linarith : Real.exp (-(s/q*η + max (d:ℝ) (1/q) * a)) ≤ 1 - a)
  rw [Real.log_exp] at L
  have K := Real.le_log_one_add_of_nonneg (x := a/(1-a)) (by positivity)
  rw [show 1 + a/(1-a) = (1-a)⁻¹ by field_simp; ring, Real.log_inv] at K
  have e : 2*(a/(1-a))/(a/(1-a)+2) = 2*a/(2-a) := by
    have : (2:ℝ) - a ≠ 0 := by linarith
    have : a/(1-a)+2 ≠ 0 := by positivity
    field_simp
    ring
  rw [e, div_le_iff₀ (by linarith)] at K
  nlinarith [mul_nonneg (mul_nonneg a0 a0) a0]

/-- The first moment identity E[V R] = (1 - q) E X + η, where R = U X. -/
theorem first_moment (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) :
    Integrable (fun i => p.V i * p.R q i) μ ∧
      ∫ i, p.V i * p.R q i ∂μ = (1-q) * ∫ i, p.X q i ∂μ + η := by
  have v := (h.moments hd hq he).one
  have x : Integrable (p.X q) μ := by simpa using h.power hq he 1
  have e : (fun i => p.V i * p.R q i) =ᵐ[μ] fun i => p.V i - q * p.X q i := by
    filter_upwards [h.positive he] with i ⟨a, b⟩
    simp only [Inputs.R, Inputs.X]
    field_simp
    ring
  refine ⟨(v.int.sub (x.const_mul q)).congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_sub v.int (x.const_mul q), v.eq, integral_const_mul]
  ring

/-- A message is at least an input damped by an independent factor. -/
private lemma step_lower (hq : 0 < q) (he : 0 < η) :
    sti μ p.V q * (1 - sti μ p.V 1) ≤ sti μ (p.X q) 1 := by
  have mV := h.copies.aemeasurable_snd
  have nV := input_nonneg h he
  have I : IndepFun (fun i => 1/(1 + p.U i)) (fun i => p.V i/(p.V i + q)) μ :=
    h.independent.comp (φ := fun y => 1/(1+y)) (ψ := fun y => y/(y+q)) (by fun_prop) (by fun_prop)
  have iU : ∫ i, 1/(1 + p.U i) ∂μ = 1 - sti μ p.V 1 := by
    have : ∫ i, 1/(1 + p.U i) ∂μ = ∫ i, 1/(1 + p.V i) ∂μ :=
      (h.copies.comp (u := fun y => 1/(1+y)) (by fun_prop)).integral_eq
    rw [this, sti, show (1:ℝ) = ∫ _, (1:ℝ) ∂μ by simp,
        ← integral_sub (by simp) (by simpa using sti_int mV nV one_pos)]
    refine integral_congr_ae (nV.mono fun i hi => ?_)
    have : 0 < 1 + p.V i := by linarith [show 0 ≤ p.V i from hi]
    have : 0 < p.V i + 1 := by linarith
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    field_simp
    ring
  have m1 : AEStronglyMeasurable (fun i => 1/(1 + p.U i)) μ :=
    ((by fun_prop : Measurable fun y : ℝ => 1/(1+y)).comp_aemeasurable
      h.copies.aemeasurable_fst).aestronglyMeasurable
  have m2 : AEStronglyMeasurable (fun i => p.V i/(p.V i + q)) μ :=
    ((by fun_prop : Measurable fun y : ℝ => y/(y+q)).comp_aemeasurable mV).aestronglyMeasurable
  rw [← iU, mul_comm, sti, sti, ← I.integral_fun_mul_eq_mul_integral m1 m2]
  refine integral_mono_of_nonneg ?_ (sti_int (meas h) h.nonneg one_pos) ?_
  · filter_upwards [h.positive he] with i ⟨u, v⟩
    simp only [Pi.zero_apply]
    positivity
  · filter_upwards [h.positive he] with i ⟨u, v⟩
    simp only [Inputs.X]
    rw [div_mul_div_comm, one_mul, div_add_one (by positivity), div_div_div_cancel_right₀ (by positivity)]
    exact div_le_div_of_nonneg_left v.le (by positivity) (by nlinarith)

omit h [IsProbabilityMeasure μ] in
private lemma exp_quad {y : ℝ} (hy : 0 ≤ y) : y - y^2/2 ≤ 1 - Real.exp (-y) := by
  have a := Real.quadratic_le_exp_of_nonneg hy
  have b : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
  have c := Real.exp_pos (-y)
  nlinarith [mul_le_mul_of_nonneg_left a c.le, sq_nonneg (y^2), sq_nonneg (y-1), sq_nonneg y,
    mul_nonneg c.le (sq_nonneg (y^2))]

/-- The inputs in terms of the messages: the mean of V/(V + t) to second order. -/
lemma input_bounds (hd : 1 ≤ (d:ℝ)) (hd2 : (d:ℝ) ≤ 2) (ht : 1/2 ≤ t) (he : 0 < η) :
    sti μ p.V t ≤ η/t + d * sti μ (p.X q) (t*d) ∧
      d * sti μ (p.X q) (t*d) - 13/2 * (η + 2 * sti μ (p.X q) 1)^2 ≤ sti μ p.V t := by
  have mX := meas h
  have nn := h.nonneg
  have d0 : 0 < (d:ℝ) := by linarith
  have t0 : 0 < t := by linarith
  set m := sti μ (p.X q) 1
  have m0 : 0 ≤ m := integral_nonneg_of_ae (nn.mono fun i hi => by
    have : 0 ≤ p.X q i := hi
    simp only [Pi.zero_apply]; positivity)
  let y := fun s : ℝ => s/t*η + d * lap μ (p.X q) (s/t/d)
  obtain ⟨S1, E1⟩ := expo_pow 1
  obtain ⟨S2, E2⟩ := expo_pow 2
  simp only [pow_one, Nat.factorial, mul_one, Nat.succ_eq_add_one] at S1 E1 E2
  norm_num at E1 E2
  have V : sti μ p.V t = ∫ s, (1 - Real.exp (-(y s))) ∂expo := by
    rw [← expo_lap h.copies.aemeasurable_snd (input_nonneg h he) t0]
    exact integral_congr_ae (expo_pos.mono fun s hs => lap_input h d0 he (by positivity))
  have y0 : ∀ᵐ s ∂expo, 0 ≤ y s := expo_pos.mono fun s hs =>
    add_nonneg (by positivity) (mul_nonneg d0.le (lap_nonneg nn (by positivity)))
  have yb : ∀ᵐ s ∂expo, y s ≤ (1+2*s)*(η+2*m) := expo_pos.mono fun s hs => by
    have a : s/t ≤ 2*s := by rw [div_le_iff₀ t0]; nlinarith
    have b := lap_le_sti mX nn (s := s/t/d) (by positivity)
    have c : s/t/d ≤ 2*s := (div_le_self (by positivity) hd).trans a
    have e : (1+s/t/d)*m ≤ (1+2*s)*m := mul_le_mul_of_nonneg_right (by linarith) m0
    have f : (d:ℝ) * lap μ (p.X q) (s/t/d) ≤ 2 * ((1+2*s)*m) :=
      mul_le_mul hd2 (b.trans e) (lap_nonneg nn (by positivity)) (by norm_num)
    have g := mul_le_mul_of_nonneg_right a he.le
    change s/t*η + _ ≤ _
    nlinarith
  have ym : Measurable y := ((measurable_id.div_const t).mul_const η).add
    (((lap_meas mX).comp ((measurable_id.div_const t).div_const (d:ℝ))).const_mul (d:ℝ))
  have q2 : Integrable (fun s : ℝ => (1+2*s)^2) expo ∧ ∫ s, (1+2*s)^2 ∂expo = 13 := by
    have e : (fun s : ℝ => (1+2*s)^2) = fun s => 1 + 4*s + 4*s^2 := by funext s; ring
    have i1 : Integrable (fun s : ℝ => 1 + 4*s) expo := (integrable_const 1).add (S1.const_mul 4)
    refine ⟨e ▸ i1.add (S2.const_mul 4), ?_⟩
    rw [e, integral_add i1 (S2.const_mul 4), integral_add (integrable_const _) (S1.const_mul 4),
        integral_const_mul,
      integral_const_mul, E1, E2]
    simp; norm_num
  have iy2 : Integrable (fun s => y s^2) expo := by
    refine (q2.1.mul_const ((η+2*m)^2)).mono' (ym.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [y0, yb] with s a b
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ a b 2
  have iy : Integrable y expo := by
    refine ((integrable_const (1:ℝ)).add iy2).mono' ym.aestronglyMeasurable ?_
    filter_upwards [y0] with s a
    rw [Real.norm_of_nonneg a, Pi.add_apply]
    nlinarith [sq_nonneg (y s - 1)]
  have ie : Integrable (fun s => 1 - Real.exp (-(y s))) expo := by
    refine iy.mono' (measurable_const.sub ym.neg.exp).aestronglyMeasurable (y0.mono fun s a => ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 a)))]
    linarith [Real.one_sub_le_exp_neg (y s)]
  have Ey : ∫ s, y s ∂expo = η/t + d * sti μ (p.X q) (t*d) := by
    have il : Integrable (fun s => (d:ℝ) * lap μ (p.X q) (s/t/d)) expo := by
      refine (iy.sub (S1.mul_const (η/t))).congr (.of_forall fun s => ?_)
      simp only [y, Pi.sub_apply]; ring
    have e : y = fun s => s*(η/t) + d * lap μ (p.X q) (s/t/d) := by funext s; simp only [y]; ring
    rw [e, integral_add (S1.mul_const _) il, integral_mul_const, E1, one_mul, integral_const_mul]
    simp_rw [div_div]
    rw [expo_lap mX nn (by positivity)]
  have E2y : ∫ s, y s^2 ∂expo ≤ 13*(η+2*m)^2 := by
    rw [← q2.2, ← integral_mul_const]
    refine integral_mono_ae iy2 (q2.1.mul_const _) ?_
    filter_upwards [y0, yb] with s a b
    rw [← mul_pow]
    exact pow_le_pow_left₀ a b 2
  rw [V, ← Ey]
  constructor
  · exact integral_mono ie iy fun s => by linarith [Real.one_sub_le_exp_neg (y s)]
  · have := integral_mono_ae (iy.sub (iy2.div_const 2)) ie (y0.mono fun s a => exp_quad a)
    simp only [Pi.sub_apply] at this
    rw [integral_sub iy (iy2.div_const 2), integral_div, Ey] at this
    rw [Ey] at *
    have e0 : 0 ≤ η/t := by positivity
    linarith

/-- **The lower bound.** A message has size of order one with probability at least of order g. -/
theorem mass_lower (hd : 1 ≤ (d:ℝ)) (hd2 : (d:ℝ) ≤ 2) (hq : 1/2 ≤ q) (hq1 : q ≤ 1) (he : 0 < η) {g : ℝ}
    (gd : g ≤ d-1) (gq : g ≤ 1/q-1) (small : η < g/240) : g/120 ≤ sti μ (p.X q) 1 := by
  have mX := meas h
  have nn := h.nonneg
  have q0 : 0 < q := by linarith
  have d0 : 0 < (d:ℝ) := by linarith
  set m := sti μ (p.X q) 1
  have m0 : 0 ≤ m := integral_nonneg_of_ae (nn.mono fun i hi => by
    have : 0 ≤ p.X q i := hi
    simp only [Pi.zero_apply]; positivity)
  have mono {k : ℝ} (hk : 0 < k) : m/max 1 k ≤ sti μ (p.X q) k ∧ (1 ≤ k → sti μ (p.X q) k ≤ m) := by
    constructor
    · rw [div_eq_inv_mul, show m = ∫ i, p.X q i/(p.X q i + 1) ∂μ from rfl, ← integral_const_mul]
      refine integral_mono_ae ((sti_int mX nn one_pos).const_mul _) (sti_int mX nn hk)
          (nn.mono fun i hi => ?_)
      have : 0 ≤ p.X q i := hi
      have a := le_max_left 1 k
      have b := le_max_right 1 k
      simp only
      rw [← div_eq_inv_mul, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) this
    · intro k1
      refine integral_mono_ae (sti_int mX nn hk) (sti_int mX nn one_pos) (nn.mono fun i hi => ?_)
      have : 0 ≤ p.X q i := hi
      exact div_le_div_of_nonneg_left this (by positivity) (by linarith)
  have S := step_lower h q0 he
  obtain ⟨-, lo⟩ := input_bounds h hd hd2 hq he
  obtain ⟨up, -⟩ := input_bounds h hd hd2 (by norm_num : (1/2:ℝ) ≤ 1) he
  rw [one_mul, div_one] at up
  have up' : sti μ p.V 1 ≤ η + 2*m :=
    up.trans (add_le_add le_rfl (mul_le_mul hd2 ((mono d0).2 hd) (integral_nonneg_of_ae (nn.mono fun i hi => by
      have : 0 ≤ p.X q i := hi
      simp only [Pi.zero_apply]; positivity)) (by norm_num)))
  have g1 : g ≤ 1 := by linarith
  by_contra! c
  -- an input is at least η
  have big : η/4 ≤ m := by
    have a : η/2 ≤ sti μ p.V q := by
      rw [show η/2 = ∫ _, η/2 ∂μ by simp]
      refine integral_mono_ae (integrable_const _)
          (sti_int h.copies.aemeasurable_snd (input_nonneg h he) q0) ?_
      filter_upwards [h.toStep.ge h.nonneg] with i ⟨_, v⟩
      have := he.trans_le v
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have : 1/2 ≤ 1 - sti μ p.V 1 := by linarith
    nlinarith
  have grow : (1+g)*m ≤ d * sti μ (p.X q) (q*d) := by
    have a := mul_le_mul_of_nonneg_left (mono (k := q*d) (by positivity)).1 d0.le
    refine le_trans ?_ a
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have : (1+g) * max 1 (q*d) ≤ d := by
      rw [mul_max_of_nonneg _ _ (by linarith)]
      refine max_le (by linarith) ?_
      have := mul_le_mul_of_nonneg_right gq q0.le
      rw [sub_mul, div_mul_cancel₀ _ q0.ne'] at this
      nlinarith
    nlinarith
  have W : (1+g)*m - 13/2*(η+2*m)^2 ≤ sti μ p.V q := by linarith
  have e0 : 0 < 1 - (η+2*m) := by linarith
  have T : ((1+g)*m - 13/2*(η+2*m)^2) * (1-(η+2*m)) ≤ m :=
    (mul_le_mul_of_nonneg_right W e0.le).trans ((mul_le_mul_of_nonneg_left (by linarith)
      (integral_nonneg_of_ae ((input_nonneg h he).mono fun i hi => by
        have : 0 ≤ p.V i := hi
        simp only [Pi.zero_apply]; positivity))).trans S)
  have m1 : 0 < m := by linarith
  have e1 : 0 < η+2*m := by linarith
  have e2 : (η+2*m)^2 ≤ 6*m*(η+2*m) := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) e1.le
  have e3 : (1+g)*m*(η+2*m) ≤ 2*m*(η+2*m) := by gcongr; linarith
  have e4 : g*m ≤ 41*(η+2*m)*m := by nlinarith [mul_pos e1 (pow_pos e1 2)]
  have := le_of_mul_le_mul_right e4 m1
  linarith

end SparseLaw.Slightly
