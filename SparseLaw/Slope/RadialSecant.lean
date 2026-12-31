module

public import SparseLaw.Slope.ResponseLimit

@[expose] public section


/-! # The exact radial secant after solving on the segment -/
open MeasureTheory Filter Topology Set Real
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Segment
open PoissonLaw Survival Stationary
variable {b : Base} {q p s : ℝ} {a c y w : RealLaw}

def read (p : ℝ) (z : Point) := p/(p+max 0 (z.1*z.2))
def meanRead (d : ℝ≥0) (a : RealLaw) (p : ℝ) := ∫ z, read p z ∂inputPair d 0 a

lemma read_meas (p : ℝ) : Measurable (read p) := by unfold read; fun_prop
lemma read_bound (hp : 0 < p) (z : Point) : |read p z| ≤ 1 := by
  have l : 0 ≤ max 0 (z.1*z.2) := le_max_left ..
  unfold read
  rw [abs_of_nonneg (by positivity),div_le_one (by positivity)]
  exact le_add_of_nonneg_right l

lemma read_int (d : ℝ≥0) (a : RealLaw) (hp : 0 < p) : Integrable (read p) (inputPair d 0 a) :=
  .of_bound (read_meas _).aestronglyMeasurable 1 (.of_forall (read_bound hp))

lemma test_bound (P : Probe b) (t : ℝ) : |pairTest P.d P.pair (read P.q) t| ≤ 2 := by
  rw [pairTest,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1+1)
    (.of_forall fun _ => (norm_add_le _ _).trans
      (add_le_add (read_bound P.hq _) (read_bound P.hq _)))).trans_eq ?_
  norm_num

lemma test_meas (P : Probe b) : Measurable (pairTest P.d P.pair (read P.q)) :=
  (show Measurable (fun v : ℝ × Point =>
    read P.q (v.2.2,V P.d v.2.1 v.1) + read P.q (V P.d v.2.1 v.1,v.2.2)) by
    unfold read V; fun_prop).stronglyMeasurable.integral_prod_right'.measurable

lemma test_eq (P : Probe b) {t : ℝ} (ht : 0 < t) :
    P.d * pairTest P.d P.pair (read P.q) t = P.D (log t) := by
  rw [Probe.D,exp_log ht,pairTest,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (P.nn.mono fun z h => ?_)
  have k := mul_nonneg h.2 (add_nonneg h.1 (div_nonneg ht.le P.dp.le))
  simp only [read,Probe.diag,Q,V,one_mul,mul_comm (z.1+t/P.d) z.2,max_eq_right k]
  ring

lemma test_live (P : Probe b) (h : Split s a y) :
    P.d * (∫ t, pairTest P.d P.pair (read P.q) t ∂y.law) =
      live y (anti P.forcing.val) + P.D 0 := by
  have j : Integrable (pairTest P.d P.pair (read P.q)) y.law :=
    .of_bound (test_meas P).aestronglyMeasurable 2 (.of_forall (test_bound P))
  have i : (fun t => P.d * pairTest P.d P.pair (read P.q) t) =ᵐ[y.law]
      fun t => P.D (log t) := h.active.mono fun _ ht => test_eq P ht
  unfold live
  simp_rw [P.forcing_anti]
  rw [integral_sub ((j.const_mul (P.d:ℝ)).congr i) (integrable_const _),
    integral_const,probReal_univ,one_smul,sub_add_cancel,← integral_const_mul]
  exact integral_congr_ae i

theorem secant (hp : 0 < p) (hq : 0 < q) (A : Fixed b.d q 0 a.law) (C : Fixed b.d p 0 c.law)
    (H : Split s a y) (J : Split s c w) {k : C1}
    (e : (atSegment b hp A C).system 1 k = (atSegment b hp A C).forcing) :
    meanRead b.d c p - meanRead b.d a q =
      meanRead b.d a p - meanRead b.d a q + price b.d a q p (anti k.val) := by
  let P := atSegment b hp A C
  have h : meanRead b.d c p - meanRead b.d a p =
      b.d*((∫ x, pairTest P.d P.pair (read P.q) x ∂c.law) -
        ∫ x, pairTest P.d P.pair (read P.q) x ∂a.law) :=
    pair_change b.d a c (read_meas p) (read_bound hp)
  rw [split_test J (test_meas P) (test_bound P),split_test H (test_meas P) (test_bound P),
    add_sub_add_left_eq_sub,← mul_sub,mul_left_comm,mul_sub,test_live P J,test_live P H,
    add_sub_add_right_eq_sub] at h
  have g := solve_test (b := b) hp hq A C H J e
  exact sub_eq_iff_eq_add.mpr (by rw [← g,← h]; ring)

end SparseLaw.Slope.LogInsert.Segment
