module

public import SparseLaw.Slope.ConditionalJetZero
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! # The opposite-child term on the surviving tree

Condition on the counts before separating the two sums. Only the first
input needs the doubled moment, even when the two input variables on
one child are arbitrarily dependent.
-/
open MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet.Parameters
open Stationary.Tree AmplitudeEdge
variable (P : Parameters) {Y Z : Forest Label → ℝ} {p : ℕ}

lemma sum_bound (hp : 1 ≤ p) (m : Measurable Y) (h : MemLp Y p P.env)
    (t : Bool) (k : ℕ) :
    Integrable (fun w => |childSum Y t k w|^p) P.env ∧
    (∫ w, |childSum Y t k w|^p ∂P.env) ≤ (k:ℝ)^p * lpNorm Y p P.env^p := by
  have c := (children P.law m t).2
  have u (i) := (c i).memLp_iff.mpr h
  have b : MemLp (childSum Y t k) p P.env := memLp_finsetSum _ fun i _ => u i
  have z : p ≠ 0 := by omega
  refine ⟨b.integrable_norm_pow z,?_⟩
  rw [← lpNorm_pow z b.aestronglyMeasurable,← mul_pow]
  apply pow_le_pow_left₀ lpNorm_nonneg
  have r := lpNorm_sum_le (s := range k) (fun i _ => u i)
    (show (1:ENNReal) ≤ p by exact_mod_cast hp)
  have e (i : ℕ) : lpNorm (fun w => Y (childAt t i w)) p P.env = lpNorm Y p P.env :=
    congrArg ENNReal.toReal ((c i).eLpNorm_eq _)
  simp only [e,sum_const,card_range,nsmul_eq_mul] at r
  convert r using 2
  ext w
  simp [childSum]

def cross (Y Z : Forest Label → ℝ) (u : Label × Forest Label) :=
  childSum Y true u.1.1 u.2 ^ 2 * childSum Z false u.1.2.1 u.2

lemma measurable_sum (t : Bool) (k : ℕ) (m : Measurable Y) :
    Measurable (childSum Y t k) := Finset.measurable_fun_sum _ fun i _ => m.comp
      ((measurable_readAt (childIndex i)).comp (measurable_readAt (sideIndex t)))

lemma cross_meas (m : Measurable Y) (n : Measurable Z) : Measurable (cross Y Z) := by
  apply measurable_from_prod_countable_right
  intro l
  exact ((measurable_sum true l.1 m).pow_const 2).mul (measurable_sum false l.2.1 n)

lemma cross_conditional (hp : 1 ≤ p) (m : Measurable Y) (n : Measurable Z)
    (h : MemLp Y (2*p : ℕ) P.env) (k : MemLp Z p P.env) (l : Label) :
    Integrable (fun w => |cross Y Z (l,w)|^p) P.env ∧
    (∫ w, |cross Y Z (l,w)|^p ∂P.env) ≤
      ((l.1:ℝ)^(2*p) * (l.2.1:ℝ)^p) *
      (lpNorm Y (2*p : ℕ) P.env^2 * lpNorm Z p P.env)^p := by
  let F (i : ℕ) (W : Forest Label → ℝ) (w : Forest Label) :=
    ∑ j ∈ range i, W (readAt (childIndex j) w)
  have M (i) (W : Forest Label → ℝ) (a : Measurable W) : Measurable (F i W) :=
    Finset.measurable_fun_sum _ fun _ _ => a.comp (measurable_readAt _)
  have ind : IndepFun (fun w => |childSum Y true l.1 w|^(2*p))
      (fun w => |childSum Z false l.2.1 w|^p) P.env := by
    have a := M l.1 Y m
    have b := M l.2.1 Z n
    exact (indep_sides P.law true).comp
      (φ := fun w => |F l.1 Y w|^(2*p)) (ψ := fun w => |F l.2.1 Z w|^p) (by fun_prop) (by fun_prop)
  obtain ⟨a,b⟩ := P.sum_bound (by omega : 1 ≤ 2*p) m h true l.1
  obtain ⟨c,d⟩ := P.sum_bound hp n k false l.2.1
  simp only [cross,abs_mul,abs_pow,mul_pow,← pow_mul]
  refine ⟨ind.integrable_mul a c,?_⟩
  refine (ind.integral_mul_eq_mul_integral a.aestronglyMeasurable c.aestronglyMeasurable).trans_le ?_
  exact (mul_le_mul b d (integral_nonneg fun _ => by positivity)
    (mul_nonneg (by positivity) (pow_nonneg lpNorm_nonneg _))).trans_eq (by ring)

lemma cross_norm {D : ℝ≥0} (cap : P.d ≤ D) (hp : 1 ≤ p) (m : Measurable Y) (n : Measurable Z)
    (h : MemLp Y (2*p : ℕ) P.env) (k : MemLp Z p P.env) :
    MemLp (cross Y Z ∘ split) p P.env ∧
    lpNorm (cross Y Z ∘ split) p P.env ≤
      (budget D (2*p) p + 1) * (lpNorm Y (2*p : ℕ) P.env^2 * lpNorm Z p P.env) := by
  have z : p ≠ 0 := by omega
  let A := lpNorm Y (2*p : ℕ) P.env^2 * lpNorm Z p P.env
  have ap : 0 ≤ A := mul_nonneg (sq_nonneg _) lpNorm_nonneg
  have b := P.count_moments cap (2*p) p
  have c := P.cross_conditional hp m n h k
  have i : Integrable (fun u => |cross Y Z u|^p) (P.law.prod P.env) := by
    have v := cross_meas m n
    refine (integrable_prod_iff (by fun_prop)).mpr ⟨.of_forall fun l => (c l).1,?_⟩
    refine (b.1.mul_const (A^p)).mono' (measurable_of_countable _).aestronglyMeasurable
      (.of_forall fun l => ?_)
    simp only [Real.norm_eq_abs,abs_pow,abs_abs]
    rw [abs_of_nonneg (integral_nonneg fun _ => by positivity)]
    exact (c l).2
  have u := memLp_of_pow z (cross_meas m n) i
  have bp := budget_nn D (2*p) p
  refine ⟨u.comp_measurePreserving (root P.law),le_of_pow_le_pow_left₀ z
    (show 0 ≤ (budget D (2*p) p + 1)*A by positivity) ?_⟩
  rw [← toReal_eLpNorm,eLpNorm_comp_measurePreserving u.aestronglyMeasurable (root P.law),
    toReal_eLpNorm,lpNorm_pow z u.aestronglyMeasurable,integral_prod _ i,mul_pow]
  refine (integral_mono i.integral_prod_left (b.1.mul_const (A^p)) (fun l => (c l).2)).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (b.2.trans ((le_add_of_nonneg_right zero_le_one).trans
    (le_self_pow₀ (by linarith) z))) (pow_nonneg ap _)

end SparseLaw.Slightly.ConditionalJet.Parameters
