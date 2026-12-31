module

public import SparseLaw.Slope.ResponseValues

@[expose] public section


/-! # Only double survival contributes to the error in the derivative -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival.Critical
open Stationary PoissonLaw LogInsert Segment
def liveRead (k : Test) (y : ℝ) := if y = 0 then 0 else k (log y)

lemma mr (k : Test) : Measurable (liveRead k) := by
  unfold liveRead
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const (k.continuous.measurable.comp measurable_log)

lemma read_bound (k : Test) (x : ℝ) : |liveRead k x| ≤ ‖k‖ := by
  unfold liveRead
  split
  · rw [abs_zero]; exact norm_nonneg _
  · exact k.norm_coe_le_norm _

lemma pay_error (k : Test) {q : ℝ} (p : 0 < q) {z : ℝ × ℝ} (h : 0 ≤ z.1 ∧ 0 ≤ z.2) :
    |pay k q z + liveRead k (message q z)/q| ≤
      (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)).indicator (fun _ => (1+‖k‖)/q) z := by
  obtain ⟨a,b⟩ := h
  rcases b.eq_or_lt with l|l
  · simp [pay,liveRead,message,← l]
  rcases a.eq_or_lt with e|e
  · simp [pay,liveRead,message,← e,l.ne',p.ne']
  rw [indicator_of_mem (show z ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) from ⟨e,l⟩)]
  have m : 0 < message q z := div_pos l (by positivity)
  rw [pay,liveRead,ite_eq_right l.ne',ite_eq_right m.ne']
  let t := z.1*z.2
  let v := k (log (message q z))
  have j : 0 < t := mul_pos e l
  have w : q ≤ q+t := le_add_of_nonneg_right j.le
  have r : t/(q+t) ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_left p.le)
  have g : |v| ≤ ‖k‖ := k.norm_coe_le_norm _
  change |t/(q+t)^2 - v/(q+t) + v/q| ≤ _
  rw [show t/(q+t)^2 - v/(q+t) + v/q = t/(q+t)/(q+t) + v*(t/(q+t))/q by
    field_simp; ring,add_div]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ t/(q+t)/(q+t)),abs_div,abs_mul,
    abs_of_pos p,abs_of_pos (by positivity : 0 < t/(q+t))]
  exact add_le_add (div_le_div₀ one_pos.le r p w)
    (div_le_div_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) r).trans g) p.le)

variable {x : ℝ} (P : Critical x)

theorem payoff (n : ℕ) (k : Test) :
    |(∫ z, pay k (P.p n) z ∂(P.b n).pair) +
      P.s n*(∫ v, k v ∂(logLaw (P.z n) : Measure ℝ))/(P.p n:ℝ)| ≤
      P.s n ^ 2 * ((1+‖k‖)/(P.p n:ℝ)) := by
  let b := P.b n
  let q := (P.p n:ℝ)
  have p := (P.p n).2.1
  have e : (∫ z, liveRead k (message q z) ∂b.pair) =
      P.s n*(∫ v, k v ∂(logLaw (P.z n) : Measure ℝ)) := by
    have h : b.pair.map (message q) = b.a.law := b.law.equation
    rw [← integral_map (measurable_message q).aemeasurable (mr k).aestronglyMeasurable,h]
    rw [split_test (P.split n) (mr k) (read_bound k)]
    change _ = P.s n*(∫ v, k v ∂(P.z n).law.map log)
    rw [integral_map measurable_log.aemeasurable k.continuous.aestronglyMeasurable,
      show liveRead k 0 = 0 by simp [liveRead],mul_zero,zero_add]
    exact congrArg (P.s n * ·) (integral_congr_ae ((P.split n).active.mono
      fun v h => by simp [liveRead,h.ne']))
  let A := Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)
  have α : MeasurableSet A := measurableSet_Ioi.prod measurableSet_Ioi
  have a : b.pair.real A = P.s n ^ 2 := by
    have j : b.inputs.real (Ioi 0) = P.s n := (num_split (P.hd n) (P.p n)).real_pos
    unfold A
    rw [Base.pair,measureReal_prod_prod,j,sq]
  have i : Integrable (pay k q) b.pair := .of_bound (pay_meas _ _).aestronglyMeasurable
    ((1+‖k‖)/q) (b.nn.mono fun _ t => pay_bound k p le_rfl t)
  have j : Integrable (fun z => liveRead k (message q z)) b.pair :=
    .of_bound ((mr k).comp (measurable_message q)).aestronglyMeasurable ‖k‖
      (.of_forall fun _ => read_bound k _)
  rw [← e,← integral_div,← integral_add i (j.div_const q),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((integrable_const ((1+‖k‖)/q)).indicator α) (b.nn.mono fun _ t => pay_error k p t)).trans_eq ?_
  rw [integral_indicator_const _ α,smul_eq_mul,a]

end SparseLaw.Slope.Survival.Critical
