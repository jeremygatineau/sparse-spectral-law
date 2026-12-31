module

public import SparseLaw.Slope.ConditionalJetMixedCount
public import Mathlib.Probability.Independence.Integration

@[expose] public section


/-! # The scalar column before dividing by the new denominator -/
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet.Parameters
open Stationary.Tree AmplitudeEdge PoissonMoments

variable (P : Parameters) {Y : Forest Label → ℝ} {w t : ℝ}
def column (Y : Forest Label → ℝ) (z : Forest Label) :=
  Y z * sumAt false Y z * sumAt true Y z
def forceAt (w : ℝ) (Y : Forest Label → ℝ) :=
  update (P.gain w) Y ∘ split

lemma force_mean (q : 1 ≤ P.d*(1-P.s*w)) (m : Measurable Y)
    (i : Integrable Y P.env) (h : (∫ z, Y z ∂P.env) = 1)
    (f : Integrable (P.forceAt w Y) P.env) :
    (∫ z, P.forceAt w Y z ∂P.env) = purePower 1 P.d P.s w := by
  have u := measurable_update m (P.gain w)
  have a : Integrable (update (P.gain w) Y) (P.law.prod P.env) := by
    rw [← (root P.law).map_eq,integrable_map_measure u.aestronglyMeasurable
      (root P.law).aemeasurable]
    exact f
  have e := (P.coefficient q 1).eq
  simp only [pow_one] at e
  simp only [forceAt,Function.comp_apply,env]
  rw [← integral_map (root P.law).aemeasurable u.aestronglyMeasurable,
    (root P.law).map_eq,integral_prod _ a,← e]
  exact integral_congr_ae (.of_forall fun l => by
    simp only [update,integral_const_mul,P.sum_mean m i h])

lemma lower_initial (b : P.Initial Y) (f : Integrable (column Y) P.env) :
    (1:ℝ)/2 ≤ ∫ z, column Y z ∂P.env := by
  let F (u : Label × Forest Label) :=
    P.gain 0 u.1 * (childSum Y true u.1.1 u.2 ^ 2 * childSum Y false u.1.2.1 u.2)
  have mf : Measurable F := ((measurable_of_countable (P.gain 0)).comp measurable_fst).mul
    (cross_meas b.meas b.meas)
  have e : column Y =ᵐ[P.env] F ∘ split := by
    filter_upwards [b.eq] with z h
    simp only [column,sumAt,Function.comp_apply,sideAt,index,Bool.false_eq_true,ite_false,ite_true,
      F,h,step,update]
    ring
  have i : Integrable F (P.law.prod P.env) := by
    rw [← (root P.law).map_eq,integrable_map_measure mf.aestronglyMeasurable
      (root P.law).aemeasurable]
    exact f.congr e
  rw [integral_congr_ae e]
  simp only [Function.comp_apply,env]
  rw [← integral_map (root P.law).aemeasurable mf.aestronglyMeasurable,
    (root P.law).map_eq,integral_prod _ i]
  refine P.lower_mixed.trans (P.mixed.eq.symm.trans_le
    (integral_mono P.mixed.int i.integral_prod_left ?_))
  intro l
  have a : 0 ≤ P.gain 0 l := by
    have := P.dp
    simp only [gain,mul_zero,sub_zero,mul_one]
    positivity
  have ind := (lists_independent P.law b.meas l.1 l.2.1).comp
    (φ := fun x : ℝ => x^2) (ψ := id) (by fun_prop) measurable_id
  have g := ind.integral_mul_eq_mul_integral
    (((measurable_sum true l.1 b.meas).pow_const 2).aestronglyMeasurable)
    (measurable_sum false l.2.1 b.meas).aestronglyMeasurable
  simp only [Pi.mul_apply,Function.comp_apply,id_eq] at g
  simp only [F,integral_const_mul,g,P.sum_mean b.meas (b.mem.integrable (by norm_num)) b.mean]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (P.second_lower b.meas b.mem b.mean _) (Nat.cast_nonneg _)) a

lemma cleared (q : 1 ≤ P.d*(1-P.s*w)) (s : 0 ≤ t) (h : ∀ᵐ z ∂P.env, 0 ≤ Y z)
    (e : Y =ᵐ[P.env] P.iterate w t Y) :
    ∀ᵐ z ∂P.env, Y z + t*column Y z = P.forceAt w Y z ∧
      Y z ≤ sumAt true Y z ∧
      0 ≤ P.gain w (z 0) - t * Y z * sumAt false Y z := by
  filter_upwards [P.sums_nn h,e] with z a v
  let A := sumAt true Y z
  let B := sumAt false Y z
  let c := P.gain w (z 0)
  have A0 : 0 ≤ A := a true _
  have B0 : 0 ≤ B := a false _
  have p := zero_lt_one.trans_le q
  have c0 : 0 ≤ c := by unfold c gain; positivity
  have c1 : c ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ q)
  have d : 1 ≤ 1+t*A*B := le_add_of_nonneg_right (by positivity)
  change Y z = c*A/(1+t*A*B) at v
  change Y z + t*(Y z*B*A) = c*A ∧ Y z ≤ A ∧ 0 ≤ c-t*Y z*B
  rw [v]
  refine ⟨?_,(div_le_self (by positivity) d).trans (mul_le_of_le_one_left A0 c1),?_⟩
  · field_simp
  rw [sub_nonneg]
  field_simp
  nlinarith

lemma lower_positive (q : 1 ≤ P.d*(1-P.s*w)) (u : 0 < w) (v : 0 < t) (r : t ≤ 2*w)
    (m : Measurable Y) (i : Integrable Y P.env) (h : (∫ z, Y z ∂P.env) = 1)
    (nn : ∀ᵐ z ∂P.env, 0 ≤ Y z) (e : Y =ᵐ[P.env] P.iterate w t Y)
    (f : Integrable (column Y) P.env) : (1:ℝ)/4 ≤ ∫ z, column Y z ∂P.env := by
  have z := (P.cleared q v.le nn e).mono fun _ h => h.1
  have g := (i.add (f.const_mul t)).congr z
  have k := P.force_mean q m i h g
  rw [← integral_congr_ae z,integral_add i (f.const_mul t),integral_const_mul,h,purePower,pow_one] at k
  have a := P.lt.trans_le q
  have s := P.hs
  have p := P.dp
  change 1 + t * _ = (P.d-P.r)/(P.d*(1-P.s*w)-P.r) at k
  have j := (eq_div_iff (sub_pos.mpr a).ne').mp k
  apply le_of_mul_le_mul_left _ (mul_pos (sub_pos.mpr a) v)
  have b : P.d*(1-P.s*w)-P.r ≤ 2*(P.d*P.s) := by
    unfold Parameters.r skipProb
    nlinarith only [mul_nonneg p.le (sq_nonneg P.s),mul_nonneg (mul_pos p s).le u.le]
  linarith only [j,mul_le_mul_of_nonneg_left r (sub_pos.mpr a).le,
    mul_le_mul_of_nonneg_right b u.le]

end SparseLaw.Slightly.ConditionalJet.Parameters
