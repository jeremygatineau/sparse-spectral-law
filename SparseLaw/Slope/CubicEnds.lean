module

public import SparseLaw.Slope.CubicOperator

@[expose] public section


/-! # The critical drift at the two ends of the log line

With M = 2 the two limiting gaps are both 1/3. The multiplier
C may have any distribution on finite strictly positive numbers.
-/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Cubic
open Slightly

def gauge : Test :=
  C1.bounded (fun u => W 2 (exp u)) (continuous_iff_continuousAt.mpr
    fun u => (W_cont (exp_pos u).le _).comp continuous_exp.continuousAt) 3 fun u => by
      obtain ⟨m,h⟩ := W_bounds (by norm_num : (0:ℝ) ≤ 2) (exp_pos u).le
      rw [Real.norm_of_nonneg (zero_le_one.trans m)]
      linarith

def low (y C t : ℝ) :=
  t/(y+t) * W 2 (C*(y+t)) +
  (1/(1+y*t)*W 2 (C*(t/(1+y*t))) + t*y/(1+y*t)*W 2 (C*(y/(1+y*t))))

def high (y C r : ℝ) :=
  1/(y*r+1) * (1+2*(C*(y*r+1)/(r+C*(y*r+1)))) +
  (r/(r+y)*W 2 (C*(1/(r+y))) + y/(r+y)*W 2 (C*(y*r/(r+y))))

variable {a : ℝ} {ν : Measure ℝ≥0∞} [IsProbabilityMeasure ν]
  {y C : ℝ} (p : 0 < y) (q : 0 < C)

include p q in
lemma low_limit : Tendsto (fun u => low y C (exp u)) atBot (𝓝 1) := by
  have h : ContinuousAt (low y C) 0 := by
    unfold low W
    fun_prop (disch := first | positivity | simp; positivity)
  have e : low y C 0 = 1 := by simp [low,W]
  exact e ▸ h.tendsto.comp Real.tendsto_exp_atBot

include p q in
lemma high_limit : Tendsto (fun u => low y C (exp u)) atTop (𝓝 4) := by
  have h : ContinuousAt (high y C) 0 := by
    unfold high W
    fun_prop (disch := first | positivity | simp; positivity)
  have e : high y C 0 = 4 := by
    simp [high,W,p.ne',q.ne']
    norm_num
  have l : Tendsto (fun u => high y C (exp u)⁻¹) atTop (𝓝 4) :=
    e ▸ h.tendsto.comp (tendsto_inv_atTop_zero.comp Real.tendsto_exp_atTop)
  refine l.congr fun u => ?_
  have m : 1/(y*(exp u)⁻¹+1) = exp u/(y+exp u) := by field_simp
  have i : C*(y*(exp u)⁻¹+1)/((exp u)⁻¹+C*(y*(exp u)⁻¹+1)) =
      C*(y+exp u)/(1+C*(y+exp u)) := by field_simp
  have j : (exp u)⁻¹ / ((exp u)⁻¹+y) = 1/(1+y*exp u) := by field_simp
  have k : 1/((exp u)⁻¹+y) = exp u/(1+y*exp u) := by field_simp
  have v : y/((exp u)⁻¹+y) = exp u*y/(1+y*exp u) := by field_simp
  have w : y*(exp u)⁻¹/((exp u)⁻¹+y) = y/(1+y*exp u) := by field_simp
  rw [high,low,m,i,j,k,v,w]
  rfl

lemma read_gauge (u : ℝ) (z : Sample) (j : 0 < z.1.toReal) :
    reading a ν 1 gauge u z = low z.1.toReal (exp (a/3*z.2)) (exp u) := by
  have w (t : ℝ) (p : 0 < t) : gauge (log t) = W 2 t := by
    change W 2 (exp (log t)) = _
    rw [exp_log p]
  simp only [reading,Skipped.eval,Skipped.c,Skipped.b,Skipped.x,Skipped.y,left,right,data,
    same,cross,A,B,Q,V,pow_one,one_mul,mul_one,div_one,zero_mul,mul_zero,zero_add,add_zero,
    low]
  rw [w _ (by positivity),w _ (by positivity),w _ (by positivity)]
  field_simp

theorem end_limit (F : Fixed a ν) {l : Filter ℝ} [l.IsCountablyGenerated] {v : ℝ}
    (h : ∀ y > 0, ∀ C > 0, Tendsto (fun u => low y C (exp u)) l (𝓝 v)) :
    Tendsto ((data a ν).branch.K gauge) l (𝓝 (2/3*v)) := by
  have t : Tendsto (fun u => ∫ z, reading a ν 1 gauge u z ∂ν.prod expo) l
      (𝓝 (∫ _z, v ∂ν.prod expo)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 4*‖gauge‖)
      (.of_forall fun _ => (mr_reading 1 gauge _).aestronglyMeasurable)
      (.of_forall fun _ => .of_forall (read_bound _ _ _)) (integrable_const _) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae F.tame.ne] with z hz
    have m := ENNReal.toReal_pos hz.1 hz.2
    exact (h _ m _ (exp_pos (a/3*z.2))).congr fun u => (read_gauge u z m).symm
  simp only [integral_const,probReal_univ,one_smul] at t
  exact (t.const_mul (2/3)).congr fun u => ((Skipped.one _ _ _).trans (action _ _ _)).symm

end SparseLaw.Slope.LogInsert.Cubic
