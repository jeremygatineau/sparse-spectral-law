module

public import SparseLaw.Slope.ConditionalJetCross

@[expose] public section


/-! # The nonlinear surviving update in the conditional normalization

For raw child sums A and B the update is gain·A/(1+t A B), with
t = δ/(d²q). Split the difference at (A',B) to keep the square
entirely on the numerator side.
-/
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet.Parameters
open Stationary.Tree AmplitudeEdge

lemma rational_bound {c t A B X Y : ℝ} (p : 0 ≤ c) (q : c ≤ 1) (u : 0 ≤ t)
    (a : 0 ≤ A) (b : 0 ≤ B) (x : 0 ≤ X) (y : 0 ≤ Y) :
    |c*A/(1+t*A*B) - c*X/(1+t*X*Y)| ≤ |c*(A-X)| + t * |A^2*(B-Y)| := by
  have h : 1 ≤ 1+t*A*B := le_add_of_nonneg_right (by positivity)
  have j : 1 ≤ 1+t*A*Y := le_add_of_nonneg_right (by positivity)
  have k : 1 ≤ 1+t*X*Y := le_add_of_nonneg_right (by positivity)
  have e : c*A/(1+t*A*Y)-c*X/(1+t*X*Y) = c*(A-X)/((1+t*A*Y)*(1+t*X*Y)) := by
    rw [div_sub_div _ _ (by positivity) (by positivity)]
    congr 1
    ring
  have f : c*A/(1+t*A*B)-c*A/(1+t*A*Y) = -(c*t*(A^2*(B-Y)))/((1+t*A*B)*(1+t*A*Y)) := by
    rw [div_sub_div _ _ (by positivity) (by positivity)]
    congr 1
    ring
  apply (abs_sub_le _ (c*A/(1+t*A*Y)) _).trans
  rw [e,f,add_comm,abs_div,abs_div,abs_neg,abs_mul (c*t),abs_mul c t,abs_of_nonneg p,abs_of_nonneg u]
  refine add_le_add (div_le_self (abs_nonneg _) ((one_le_mul_of_one_le_of_one_le j k).trans
    (le_abs_self _))) ?_
  exact (div_le_self (by positivity) ((one_le_mul_of_one_le_of_one_le h j).trans
    (le_abs_self _))).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left u q) (abs_nonneg _))

variable (P : Parameters) {w t : ℝ} {Y Z : Forest Label → ℝ}

def raw (w t : ℝ) (Y : Forest Label → ℝ) (u : Label × Forest Label) :=
  P.gain w u.1 * childSum Y true u.1.1 u.2 /
    (1 + t * childSum Y true u.1.1 u.2 * childSum Y false u.1.2.1 u.2)

def iterate (w t : ℝ) (Y : Forest Label → ℝ) := P.raw w t Y ∘ split

lemma raw_meas (m : Measurable Y) : Measurable (P.raw w t Y) := by
  apply measurable_from_prod_countable_right
  intro l
  have a := measurable_sum true l.1 m
  have b := measurable_sum false l.2.1 m
  unfold raw
  dsimp only
  fun_prop

lemma iterate_meas (m : Measurable Y) : Measurable (P.iterate w t Y) :=
  (P.raw_meas m).comp (root P.law).measurable

lemma sums_nn (h : ∀ᵐ w ∂P.env, 0 ≤ Y w) :
    ∀ᵐ z ∂P.env, ∀ b k, 0 ≤ childSum Y b k (split z).2 := by
  have u := (readAt_preserving P.law Nat.succ_injective).quasiMeasurePreserving.ae
    (ae_all_iff.mpr fun b => ae_all_iff.mpr fun i =>
      (child_preserving P.law b i).quasiMeasurePreserving.ae h)
  filter_upwards [u] with z hz b k
  exact sum_nonneg fun i _ => hz b i

lemma iteration_bound (q : 1 ≤ P.d*(1-P.s*w)) (u : 0 ≤ t)
    (h : ∀ᵐ z ∂P.env, 0 ≤ Y z) (k : ∀ᵐ z ∂P.env, 0 ≤ Z z) :
    ∀ᵐ z ∂P.env, |P.iterate w t Y z - P.iterate w t Z z| ≤
      |update (P.gain w) (Y-Z) (split z)| + t*|cross Y (Y-Z) (split z)| := by
  filter_upwards [P.sums_nn h,P.sums_nn k] with z a b
  have p := zero_lt_one.trans_le q
  have r := rational_bound (c := P.gain w (split z).1) (by unfold gain; positivity)
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ q)) u
    (a true (split z).1.1) (a false (split z).1.2.1) (b true (split z).1.1)
      (b false (split z).1.2.1)
  simpa only [iterate,raw,Function.comp_apply,update,cross,childSum,Pi.sub_apply,
    sum_sub_distrib] using r

end SparseLaw.Slightly.ConditionalJet.Parameters
