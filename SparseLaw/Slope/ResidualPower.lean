module

public import SparseLaw.Slope.Drift
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section


/-! # Truncated small powers after deleting a child

The same calculation treats either sign of the power. In the negative
case keep the event that the residual sum is below the cutoff. The
pointwise inequality is independent of the count and of its law.
-/
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
open PoissonLaw Survival
namespace Power
local notation "E" => ENNReal.ofReal

def T (q r M x : ℝ) := min ((x/q)^r) M
def gain (d q r : ℝ) := max 1 ((1/(d*q))^r)
variable {d q r M x y : ℝ}

lemma mt (q r M : ℝ) : Measurable (T q r M) := by unfold T; fun_prop
lemma nonneg (hq : 0 < q) (hm : 0 ≤ M) (hx : 0 ≤ x) : 0 ≤ T q r M x :=
  le_min (Real.rpow_nonneg (div_nonneg hx hq.le) _) hm

lemma zero (hr : r ≠ 0) (hm : 0 ≤ M) : T q r M 0 = 0 := by
  simp [T,Real.zero_rpow hr,hm]

lemma int {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ᵐ x ∂μ, 0 ≤ x) (hq : 0 < q)
    (r : ℝ) (hm : 0 ≤ M) : Integrable (T q r M) μ := by
  refine .of_bound (mt _ _ _).aestronglyMeasurable M ?_
  filter_upwards [h] with x hx
  rw [Real.norm_of_nonneg (nonneg hq hm hx)]
  exact min_le_right _ _

lemma ratio (hq : 0 < q) (hm : 0 ≤ M) (hx : 0 < x) (h : x ≤ y) (hr : r ≤ 1) :
    T q r M y / y ≤ T q r M x / x := by
  have e (z : ℝ) (hz : 0 < z) :
      T q r M z / z = min (z^(r-1)/q^r) (M/z) := by
    rw [T,← min_div_div_right hz.le,Real.div_rpow hz.le hq.le,Real.rpow_sub_one hz.ne',
      div_right_comm]
  rw [e y (hx.trans_le h),e x hx]
  exact min_le_min (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hx h (sub_nonpos.mpr hr)) (Real.rpow_nonneg hq.le _))
    (div_le_div_of_nonneg_left hm hx h)

lemma scale (hd : 0 < d) (hq : 0 < q) (hm : 0 ≤ M) (hx : 0 ≤ x) :
    T q r M (x/d) ≤ gain d q r * T 1 r M x := by
  have l : 1 ≤ gain d q r := le_max_left ..
  unfold T
  rw [div_one,show x/d/q = 1/(d*q)*x by ring,
    Real.mul_rpow (by positivity) hx,mul_min_of_nonneg _ _ (zero_le_one.trans l)]
  exact min_le_min (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hx _))
    (le_mul_of_one_le_left hm l)

lemma residual {S : Set ℝ} (down : ∀ ⦃x y⦄, 0 ≤ x → x ≤ y → y ∈ S → x ∈ S)
    (hd : 0 < d) (hq : 0 < q) (hm : 0 ≤ M) (hr : r ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y*(S.indicator (T q r M) (x+y/d)/(x+y/d)) ≤
      S.indicator (fun _ => d*gain d q r*T 1 r M y) x := by
  by_cases h : x+y/d ∈ S
  · rw [indicator_of_mem h,indicator_of_mem (down hx (le_add_of_nonneg_right
      (div_nonneg hy hd.le)) h)]
    rcases hy.eq_or_lt with j|p
    · rw [← j,zero_mul]
      exact mul_nonneg (mul_nonneg hd.le (zero_le_one.trans (le_max_left ..)))
        (nonneg one_pos hm le_rfl)
    refine (mul_le_mul_of_nonneg_left (ratio hq hm (div_pos p hd)
      (le_add_of_nonneg_left hx) hr) hy).trans ?_
    rw [show y*(T q r M (y/d)/(y/d)) = d*T q r M (y/d) by field_simp, mul_assoc]
    exact mul_le_mul_of_nonneg_left (scale hd hq hm hy) hd.le
  rw [indicator_of_notMem h,zero_div,mul_zero]
  exact indicator_nonneg (fun _ _ => mul_nonneg
    (mul_nonneg hd.le (zero_le_one.trans (le_max_left ..))) (nonneg one_pos hm hy)) _

end Power
end SparseLaw.Slope.LogInsert
