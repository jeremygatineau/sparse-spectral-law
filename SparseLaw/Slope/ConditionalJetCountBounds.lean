module

public import SparseLaw.Slope.ConditionalJetCounts
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Uniform moments of the actual surviving counts

The conditioning event costs a factor of order s⁻². Every accepted
pair contributes at least two powers of s, even on the axes.
-/
open MeasureTheory Real
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet.Parameters
open AmplitudeEdge
variable (P : Parameters) {D : ℝ≥0}

lemma survival_lt : P.s < 1 := by linarith only [P.eq,exp_pos (-(P.d*P.s))]

lemma mass_lower : P.s^2 ≤ P.mass := by
  have e := (extinction_margin P.hd P.hs P.eq).1
  have h := mul_le_mul_of_nonneg_right e.le (sub_pos.mpr P.survival_lt).le
  rw [mass,r,skipProb,sq]
  apply mul_le_mul_of_nonneg_left _ P.hs.le
  nlinarith

lemma weight_bound (h : P.d ≤ D) (i : ℕ) :
    poissonWeight P.intensity i ≤ P.s^i * (exp D * poissonWeight D i) := by
  have dp := P.dp
  have sp := P.hs
  have e : exp (-(P.d*P.s)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  unfold poissonWeight
  rw [show (P.intensity:ℝ) = P.d*P.s from rfl,mul_pow,
    ← mul_div_assoc,← mul_assoc (exp (D:ℝ)),← exp_add,add_neg_cancel,exp_zero,one_mul,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_comm (P.s^i)]
  exact (mul_le_of_le_one_left (by positivity) e).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dp.le h _) (by positivity))

lemma domination (h : P.d ≤ D) (z : ℕ × ℕ) :
    P.count z ≤ exp D ^ 2 * (poissonWeight D z.1 * poissonWeight D z.2) := by
  have u := @poissonWeight_nonneg D z.1
  have v := @poissonWeight_nonneg D z.2
  have p := P.hs
  unfold count
  split
  · positivity
  next a =>
    have k : 2 ≤ z.1 + z.2 := by
      rcases z with ⟨i,j⟩
      simp only [Prod.mk.injEq] at a
      omega
    rw [div_le_iff₀ P.mp]
    refine (mul_le_mul (P.weight_bound h z.1) (P.weight_bound h z.2)
      poissonWeight_nonneg (by positivity)).trans ?_
    have r := (pow_le_pow_of_le_one p.le P.survival_lt.le k).trans P.mass_lower
    rw [pow_add] at r
    refine le_trans ?_ (mul_le_mul_of_nonneg_left r (by positivity))
    exact le_of_eq (by ring)

def budget (D : ℝ≥0) (p q : ℕ) := exp D ^ 2 * (countMoment D p * countMoment D q)

lemma budget_nn (D : ℝ≥0) (p q : ℕ) : 0 ≤ budget D p q :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (countMoment_nonneg _ _) (countMoment_nonneg _ _))

theorem count_moments (h : P.d ≤ D) (p q : ℕ) :
    Integrable (fun z : Label => (z.1:ℝ)^p * (z.2.1:ℝ)^q) P.law ∧
    (∫ z, (z.1:ℝ)^p * (z.2.1:ℝ)^q ∂P.law) ≤ budget D p q := by
  let a (k i : ℕ) := poissonWeight D i * (i:ℝ)^k
  have pos (k) : 0 ≤ a k := fun i => mul_nonneg poissonWeight_nonneg (by positivity)
  have H (k) : HasSum (a k) (countMoment D k) := hasSum_countMoment D k
  have b := ((H p).mul (H q) ((H p).summable.mul_of_nonneg (H q).summable (pos p) (pos q))).mul_left
    (exp D ^ 2)
  have bp : 0 ≤ fun z : ℕ × ℕ => exp D ^ 2 * (a p z.1 * a q z.2) :=
    fun z => mul_nonneg (sq_nonneg _) (mul_nonneg (pos p _) (pos q _))
  have B := b.mul P.length_sum (b.summable.mul_of_nonneg P.length_sum.summable bp P.length_nn)
  let f (z : Label) := (z.1:ℝ)^p * (z.2.1:ℝ)^q
  have comp (z : Index) : P.prob z * f (label z) ≤
      exp D ^ 2 * (a p z.1.1 * a q z.1.2) * P.length z.2 := by
    have m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (P.domination h z.1) (P.length_nn z.2)) (show 0 ≤ f (label z) by unfold f; positivity)
    refine m.trans_eq ?_
    unfold f label a
    ring
  have t := Summable.of_nonneg_of_le
    (fun z => mul_nonneg (P.nn z) (by unfold f; positivity)) comp B.summable
  have u := P.expect (f := f) (by intro z; unfold f; positivity) t.hasSum
  rw [mul_one] at B
  exact ⟨u.int,u.eq.trans_le (hasSum_le comp t.hasSum B)⟩

end SparseLaw.Slightly.ConditionalJet.Parameters
