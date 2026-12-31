module

public import SparseLaw.Slope.PayLimit

@[expose] public section


/-! # The expected derivative functional along the physical family -/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Stationary LogInsert LogInsert.Segment
variable {d : ℝ≥0} (hd : 1 < (d:ℝ))

def inputs (x : Price) := mixture d 0 (law hd x)
def numerator (x : Price) :=
  ((live_spec hd x).inputs (spec hd x).1.1 (zero_lt_one.trans hd) x.2.1).choose

lemma num_split (x : Price) : Split (1-chi d) (inputs hd x) (numerator hd x) :=
  ((live_spec hd x).inputs (spec hd x).1.1 (zero_lt_one.trans hd) x.2.1).choose_spec.1

lemma trial_cont : Continuous fun x : Price => trial x (inputs hd x) (numerator hd x) := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_seq_tendsto.mpr fun y Y => ?_
  have L := input_limit (a := law hd x) (m := fun n => law hd (y n)) (ds := fun _ => d)
    (v := fun _ => 0) (η := 0) (zero_lt_one.trans hd) tendsto_const_nhds tendsto_const_nhds
    (((law_cont hd).tendsto _).comp Y)
  have N := log_limit (num_split hd x).active
    (live_limit (num_split hd x) (fun n => num_split hd (y n)) L)
  exact (ProbabilityMeasure.continuous_prod.tendsto _).comp
    ((((continuous_diracProba.comp continuous_subtype_val).tendsto _).comp Y).prodMk_nhds
      ((ProbabilityMeasure.continuous_prod.tendsto _).comp (L.prodMk_nhds N)))

def eval (k : Test) (x : Price) := ∫ z, pay k x z ∂(base hd x).pair

theorem eval_cont (k : Test) : Continuous (eval hd k) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h := half_pos x.2.1
  have e (y : Price) (hy : (x:ℝ)/2 ≤ y) : eval hd k y = (1-chi d)*
      ∫ z, safeTest k h z ∂(trial y (inputs hd y) (numerator hd y) : Measure Triple) :=
    split_pay k h hy (base hd y).sum_nn (num_split hd y)
  unfold ContinuousAt
  rw [e x (half_lt_self x.2.1).le]
  have L := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    ((trial_cont hd).tendsto x) (safeTest k h)
  refine (L.const_mul (1-chi d)).congr' ?_
  filter_upwards [(continuous_subtype_val.tendsto x).eventually
    (lt_mem_nhds (half_lt_self x.2.1))] with y hy using (e _ hy.le).symm

lemma eval_diff (k g : Test) (y : Price) {l : ℝ} (hl : 0 < l) (hy : l ≤ (y:ℝ)) :
    |eval hd g y-eval hd k y| ≤ ‖g-k‖/l := by
  let b := base hd y
  have i (f : Test) : Integrable (pay f y) b.pair :=
    .of_bound (pay_meas _ _).aestronglyMeasurable _ (b.nn.mono fun _ h => pay_bound f hl hy h)
  unfold eval
  rw [← integral_sub (i g) (i k),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ‖g-k‖/l) ?_).trans_eq (by simp [b])
  filter_upwards [b.nn] with z h
  rw [Real.norm_eq_abs,pay,pay,sub_sub_sub_cancel_left,abs_sub_comm]
  by_cases e : z.2 = 0
  · simp only [e,ite_true,sub_self,abs_zero]; positivity
  have j := hy.trans (le_add_of_nonneg_right (mul_nonneg h.1 h.2))
  rw [ite_eq_right e,ite_eq_right e,← sub_div,abs_div,abs_of_pos (hl.trans_le j)]
  exact div_le_div₀ (norm_nonneg _) ((g-k).norm_coe_le_norm _) hl j

lemma eval_limit {x : Price} {g : Price → Test} {k : Test} (L : Tendsto g (𝓝 x) (𝓝 k)) :
    Tendsto (fun y => eval hd (g y) y) (𝓝 x) (𝓝 (eval hd k x)) := by
  have V : Tendsto (fun y => eval hd (g y) y-eval hd k y) (𝓝 x) (𝓝 0) := by
    have h := half_pos x.2.1
    refine squeeze_zero_norm' ?_ (show Tendsto (fun y => ‖g y-k‖/((x:ℝ)/2)) (𝓝 x) (𝓝 0)
      from by simpa using (L.sub (tendsto_const_nhds (x := k))).norm.div_const ((x:ℝ)/2))
    filter_upwards [(continuous_subtype_val.tendsto x).eventually
      (lt_mem_nhds (half_lt_self x.2.1))] with y hy using eval_diff hd k _ _ h hy.le
  simpa only [sub_add_cancel,zero_add] using V.add ((eval_cont hd k).tendsto x)

end SparseLaw.Slope.Survival
