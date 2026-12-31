module

public import SparseLaw.Slope.RescaleMarks

@[expose] public section


/-! # Exact transport of insertion and radial forcing at different degrees

The transformed test is evaluated at u+log α. The branch coefficients
are unchanged, and each pulled-back operator acquires the single
prefactor d′/d from the Poisson insertion.
-/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert

def translated (t : ℝ) (f : Test) : Test := C1.bounded (fun u => f (u+t))
  (f.continuous.comp (continuous_id.add continuous_const)) ‖f‖ fun _ => f.norm_coe_le_norm _
def C1.shift (f : C1) (t : ℝ) : C1 :=
  ⟨(translated t f.val,translated t f.slope),fun u => by
    have d := (f.deriv (u+t)).comp u ((hasDerivAt_id' u).add_const t)
    rw [mul_one] at d
    exact d⟩

namespace Base
variable (b c : Base)
variable {t : ℝ} {z : ℝ × ℝ}

lemma scaled_V (z : ℝ × ℝ) (t : ℝ) :
    V b.d (b.scaled c z).1 t = b.scaleMark c * V c.d z.1 (b.scaleMark c*t) := by
  have a := b.scale_pos c
  have d := b.dp
  unfold V scaled
  dsimp
  rw [b.degree_ratio c,← b.scale_sq c]
  field_simp

lemma scaled_Q (z : ℝ × ℝ) (t : ℝ) :
    Q b.d (b.anchored c).q 1 (b.scaled c z).1 (b.scaled c z).2 t =
      b.rate c * Q c.d c.q 1 z.1 z.2 (b.scaleMark c*t) := by
  rw [Q,b.scaled_V]
  change b.rate c*c.q+1*(b.scaleMark c*z.2)*(b.scaleMark c*_) = _
  rw [Q,← b.scale_sq c]
  ring

lemma scaled_coeffs (ht : 0 < t) (h : 0 ≤ z.1 ∧ 0 ≤ z.2) :
    (b.anchored c).c t (b.scaled c z) = c.probe.c (b.scaleMark c*t) z ∧
    (b.anchored c).r t (b.scaled c z) = c.probe.r (b.scaleMark c*t) z ∧
    (b.anchored c).diag t (b.scaled c z) = c.probe.diag (b.scaleMark c*t) z := by
  have a := b.scale_pos c
  have m := b.rate_pos c
  have d := b.dp
  have D := c.dp
  have p := c.hq
  obtain ⟨i,j⟩ := h
  let x := V c.d z.1 (b.scaleMark c*t)
  let w := Q c.d c.q 1 z.1 z.2 (b.scaleMark c*t)
  have X : 0 < x := by unfold x V; positivity
  have W : 0 < w := by unfold w Q V; positivity
  simp only [Probe.c,Probe.r,Probe.diag,Probe.d,same,cross,b.scaled_Q,b.scaled_V]
  change (b.rate c*c.q*t/(b.d*(b.scaleMark c*x)*(b.rate c*w)) =
      c.q*(b.scaleMark c*t)/(c.d*x*w)) ∧
    (1*t*(b.scaleMark c*z.2)/(b.d*(b.rate c*w)) =
      1*(b.scaleMark c*t)*z.2/(c.d*w)) ∧ b.rate c*c.q/(b.rate c*w) = c.q/w
  rw [b.degree_ratio c,← b.scale_sq c]
  constructor
  · field_simp
  constructor <;> field_simp

lemma scaled_images (z : ℝ × ℝ) (t : ℝ) :
    (c.probe.plus (b.scaleMark c*t) z).1 =
       b.scaleMark c * ((b.anchored c).plus t (b.scaled c z)).1 ∧
    (c.probe.minus (b.scaleMark c*t) z).1 =
       b.scaleMark c * ((b.anchored c).minus t (b.scaled c z)).1 := by
  have i := b.scale_pos c
  simp only [Probe.plus,Probe.minus,Probe.d,A,B,b.scaled_Q,b.scaled_V]
  change V c.d z.1 _ / Q c.d c.q 1 z.1 z.2 _ =
      b.scaleMark c * (b.scaleMark c*V c.d z.1 _ / (b.rate c * Q c.d c.q 1 z.1 z.2 _)) ∧
    z.2 / Q c.d c.q 1 z.1 z.2 _ =
      b.scaleMark c * (b.scaleMark c*z.2 / (b.rate c * Q c.d c.q 1 z.1 z.2 _))
  rw [← b.scale_sq c]
  have e (x y : ℝ) : x/y = b.scaleMark c*(b.scaleMark c*x/(b.scaleMark c^2*y)) := by
    rw [← mul_div_assoc,← mul_assoc,← sq,mul_div_mul_left _ _ (pow_ne_zero 2 i.ne')]
  exact ⟨e _ _,e _ _⟩

lemma scale_test (f : C1) (ht : 0 < t) (h : 0 ≤ z.1 ∧ 0 ≤ z.2) :
    c.probe.test f.val (b.scaleMark c*t) z =
      b.rate c * (b.anchored c).test (f.shift (log (b.scaleMark c))).val t (b.scaled c z) := by
  obtain ⟨m,n,_⟩ := b.scaled_coeffs c ht h
  obtain ⟨u,v⟩ := b.scaled_images c z t
  have a := b.scale_pos c
  have I : 0 < ((b.anchored c).plus t (b.scaled c z)).1 := by
    obtain ⟨i,j⟩ := h
    have d := b.dp
    have p := (b.anchored c).hq
    unfold Probe.plus A Q V scaled
    dsimp
    positivity
  have X : c.probe.x (b.scaleMark c*t) z =
      (b.anchored c).x t (b.scaled c z)+log (b.scaleMark c) := by
    rw [Probe.x,u,Real.log_mul a.ne' I.ne',add_comm]
    rfl
  rw [Probe.test,Probe.test,m,n,X]
  have J : c.probe.r (b.scaleMark c*t) z * f.val (c.probe.y (b.scaleMark c*t) z) =
      c.probe.r (b.scaleMark c*t) z *
        (f.shift (log (b.scaleMark c))).val ((b.anchored c).y t (b.scaled c z)) := by
    rcases h.2.eq_or_lt with j|j
    · simp [Probe.r,cross,← j]
    have Y : 0 < ((b.anchored c).minus t (b.scaled c z)).1 := by
      have d := b.dp
      have p := (b.anchored c).hq
      have i := h.1
      unfold Probe.minus B Q V scaled
      dsimp
      positivity
    rw [Probe.y,v,Real.log_mul a.ne' Y.ne',add_comm]
    rfl
  rw [J,← mul_assoc]
  exact congrArg (· * _) (b.degree_ratio c)

lemma transport (f : C1) :
    (c.probe.operator f).shift (log (b.scaleMark c)) =
      b.rate c • (b.anchored c).operator (f.shift (log (b.scaleMark c))) := by
  apply C1.ext
  intro u
  change (c.probe.operator f).val (u+log (b.scaleMark c)) =
      b.rate c * ((b.anchored c).operator (f.shift (log (b.scaleMark c)))).val u
  rw [Probe.operator_val,Probe.operator_val,exp_add,exp_log (b.scale_pos c),mul_comm (exp u),
    Probe.L_eq,Probe.L_eq]
  have e : (b.anchored c).pair = c.pair.map (b.scaled c) := rfl
  rw [e,integral_map (b.scaled_meas c).aemeasurable
    ((b.anchored c).mtest _ _).aestronglyMeasurable,← integral_const_mul]
  exact integral_congr_ae (c.nn.mono fun _ h => b.scale_test c f (exp_pos u) h)

lemma transport_forcing :
    c.probe.forcing.shift (log (b.scaleMark c)) = b.rate c • (b.anchored c).forcing := by
  apply C1.ext
  intro u
  change c.probe.G (u+log (b.scaleMark c)) = b.rate c * (b.anchored c).G u
  have e : (b.anchored c).pair = c.pair.map (b.scaled c) := rfl
  rw [Probe.G,Probe.G,exp_add,exp_log (b.scale_pos c),mul_comm (exp u),e,
    integral_map (b.scaled_meas c).aemeasurable
      ((b.anchored c).mload _).aestronglyMeasurable,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [c.nn] with z h
  obtain ⟨_,j,l⟩ := b.scaled_coeffs c (exp_pos u) h
  rw [Probe.load,Probe.load,j,l]
  change -(2*(c.d:ℝ))*_ = b.rate c * (-(2*(b.d:ℝ))*_)
  rw [b.degree_ratio c]
  ring

end Base
end SparseLaw.Slope.LogInsert
