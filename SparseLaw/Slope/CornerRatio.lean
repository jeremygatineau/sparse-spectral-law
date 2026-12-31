module

public import SparseLaw.Slope.CornerMean

@[expose] public section


/-! # The radial observable divided by the mean constraint -/
open MeasureTheory Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner.Trial
open PoissonLaw Stationary LogInsert Segment
variable {d : ℝ≥0} {D : ℝ} (T : Trial d D)
def ratio := T.theta/T.lambda

lemma scaled_pair :
    T.U.law.prod T.U.law =
      (inputPair d 0 (law T.hd T.q)).map
        (fun z : ℝ × ℝ => (z.1/T.μ,z.2/T.μ)) := by
  unfold U X
  rw [rescale_input _ T.dp]
  exact Measure.map_prod_map (inputs T.hd T.q).law (inputs T.hd T.q).law
    (by fun_prop : Measurable (fun x : ℝ => x/T.μ)) (by fun_prop)

lemma mass : 1 - meanRead d (law T.hd T.q) T.q = T.δ * (s d * (s d * T.theta)) := by
  let a := law T.hd T.q
  let f := fun z : ℝ × ℝ => z.1 * T.F z
  have b : (∫ z, f z ∂T.U.law.prod T.U.law) = s d*(s d*T.theta) := by
    rw [switch T.up.pos T.up.le T.up.law
      (fun _ => by simp [F,update]) (by simp) T.theta_int]
    simp [theta]
  have m : Measurable f := measurable_fst.mul T.mf
  rw [← b,T.scaled_pair,integral_map (by fun_prop) m.aestronglyMeasurable,← integral_const_mul]
  have i : Integrable (Segment.read T.q) (inputPair d 0 a) := read_int _ _ T.qp
  have j : (∫ _z, (1:ℝ) ∂inputPair d 0 a) = 1 := by simp
  rw [meanRead,← j,← integral_sub (integrable_const _) i]
  apply integral_congr_ae
  filter_upwards [(base T.hd T.q).nn] with z h
  obtain ⟨v,w⟩ := h
  have p := T.pos
  have q := T.qp
  simp only [Segment.read,max_eq_right (mul_nonneg v w),f,F,update,δ]
  field_simp
  ring

theorem radial :
    1 - meanRead d (law T.hd T.q) T.q = (s d)^2 * T.w * T.ratio := by
  have p : 0 < T.lambda := pos_of_mul_pos_right (T.balance ▸ T.wp) T.dpow.le
  rw [T.mass,T.balance,ratio]
  field_simp

end SparseLaw.Slope.Survival.Corner.Trial
