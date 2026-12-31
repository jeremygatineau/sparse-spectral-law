module

public import SparseLaw.Slope.RadialSecant

@[expose] public section


/-! # Differentiation of the explicit price change

Freeze both the pair law and the solution k. The inserted primitive
has zero increment when the numerator is zero. At positive numerator
its derivative is −k(log X)/(p+UV).
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert
open PoissonLaw Survival Stationary
namespace Segment

def pay (k : Test) (p : ℝ) (z : Point) :=
  z.1*z.2/(p+z.1*z.2)^2 - if z.2 = 0 then 0 else k (log (message p z))/(p+z.1*z.2)

lemma pay_meas (k : Test) (p : ℝ) : Measurable (pay k p) := by
  unfold pay
  have h : Measurable (fun z : Point => z.1*z.2/(p+z.1*z.2)^2) := by fun_prop
  refine h.sub (Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    measurable_const ?_)
  exact (k.continuous.measurable.comp (measurable_log.comp (measurable_message _))).div (by fun_prop)

variable {p l : ℝ} {z : Point}

lemma pay_bound (k : Test) (hl : 0 < l) (hp : l ≤ p) (h : 0 ≤ z.1 ∧ 0 ≤ z.2) :
    |pay k p z| ≤ (1+‖k‖)/l := by
  have j := mul_nonneg h.1 h.2
  have m := hp.trans (le_add_of_nonneg_right j)
  have i := hl.trans_le m
  unfold pay
  rw [add_div]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (by positivity),sq,← div_div]
    exact div_le_div₀ (by positivity) ((div_le_one i).mpr (le_add_of_nonneg_left (hl.trans_le hp).le)) hl m
  · split
    · rw [abs_zero]; positivity
    rw [abs_div,abs_of_pos i]
    exact div_le_div₀ (norm_nonneg _) (k.norm_coe_le_norm _) hl m

def shift (q : ℝ) (k : Test) (p : ℝ) (z : Point) :=
  anti k (log (message p z)) - anti k (log (message q z))

lemma shift_meas (q : ℝ) (k : Test) (p : ℝ) : Measurable (shift q k p) :=
  ((anti_cont k).measurable.comp (measurable_log.comp (measurable_message _))).sub
    ((anti_cont k).measurable.comp (measurable_log.comp (measurable_message _)))

lemma pay_deriv (q : ℝ) (k : Test) (hp : 0 < p) (h : 0 ≤ z.1 ∧ 0 ≤ z.2) :
    HasDerivAt (fun t => read t z + shift q k t z) (pay k p z) p := by
  have i := mul_nonneg h.1 h.2
  have D := (hasDerivAt_id' p).add_const (z.1*z.2)
  have j : 0 < p+z.1*z.2 := by positivity
  have g : HasDerivAt (fun t => read t z) (z.1*z.2/(p+z.1*z.2)^2) p := by
    simp only [read,max_eq_right i]
    refine ((hasDerivAt_id' p).div D j.ne').congr_deriv ?_
    ring
  unfold pay
  refine g.add ?_
  by_cases t : z.2 = 0
  · simp [t,shift,message]
    exact hasDerivAt_const _ _
  rw [ite_eq_right t]
  have m : HasDerivAt (fun r => message r z) (-(z.2/(p+z.1*z.2)^2)) p := by
    refine ((hasDerivAt_const p z.2).div D j.ne').congr_deriv ?_
    ring
  have k0 : message p z ≠ 0 := div_ne_zero t j.ne'
  refine (((anti_deriv k _).comp p (m.log k0)).sub_const _).congr_deriv ?_
  unfold message
  field_simp

end Segment
namespace Base
open Segment
variable (b : Base) {p : ℝ}

def curve (k : Test) (p : ℝ) := ∫ z, read p z + shift b.q k p z ∂b.pair

lemma shift_int (hp : 0 < p) (k : Test) : Integrable (shift b.q k p) b.pair := by
  refine .of_bound (shift_meas _ _ _).aestronglyMeasurable (‖k‖ * |log p-log b.q|) ?_
  filter_upwards [b.nn] with z h
  exact (diff_bound (K := ‖k‖₊) (anti_deriv k) (fun _ => k.norm_coe_le_norm _) _ _).trans
    (mul_le_mul_of_nonneg_left (price_bound hp b.hq h) (norm_nonneg _))

lemma curve_eq (hp : 0 < p) (k : Test) :
    b.curve k p = meanRead b.d b.a p + price b.d b.a b.q p (anti k) :=
  integral_add (read_int _ _ hp) (b.shift_int hp k)

lemma curve_base (k : Test) : b.curve k b.q = meanRead b.d b.a b.q := by
  rw [b.curve_eq b.hq,price]
  simp

lemma shift_diff (hp : 0 < p) (g k : Test) :
    |price b.d b.a b.q p (anti g) - price b.d b.a b.q p (anti k)| ≤ ‖g-k‖ * |log p-log b.q| := by
  have e : price b.d b.a b.q p (anti g) - price b.d b.a b.q p (anti k) =
      price b.d b.a b.q p (anti (g-k)) := by
    change (∫ z, shift b.q g p z ∂b.pair) - (∫ z, shift b.q k p z ∂b.pair) = _
    rw [← integral_sub (b.shift_int hp g) (b.shift_int hp k)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have u (v : ℝ) : anti (g-k) v = anti g v - anti k v :=
      intervalIntegral.integral_sub (g.continuous.intervalIntegrable _ _)
        (k.continuous.intervalIntegrable _ _)
    simp only [shift,u]
    ring
  rw [e]
  exact price_le (b := b) hp b.hq b.law _

theorem curve_deriv (k : Test) : HasDerivAt (b.curve k) (∫ z, pay k b.q z ∂b.pair) b.q := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun p z => read p z + shift b.q k p z) (F' := pay k)
    (s := Ioi (b.q/2)) (x₀ := b.q) (bound := fun _ => (1+‖k‖)/(b.q/2))
    (lt_mem_nhds (half_lt_self b.hq))
    (.of_forall fun _ => ((read_meas _).add (shift_meas _ _ _)).aestronglyMeasurable)
    ((read_int b.d b.a b.hq).add (b.shift_int b.hq k)) (pay_meas _ _).aestronglyMeasurable
    (b.nn.mono fun _ h t ht => pay_bound _ (half_pos b.hq) (le_of_lt ht) h)
    (integrable_const _) (b.nn.mono fun _ h t ht => pay_deriv _ _ ((half_pos b.hq).trans ht) h)).2

end Base
end SparseLaw.Slope.LogInsert
