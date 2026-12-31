module

public import SparseLaw.Slope.ConditionalJetStationary
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! # Child sums on the common label space -/
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet.Parameters
open Stationary.Tree AmplitudeEdge
variable (P : Parameters) {Y : Forest Label → ℝ} {p : ℕ}

def index (b : Bool) (l : Label) := if b then l.1 else l.2.1

def sideAt (b : Bool) (Y : Forest Label → ℝ) (u : Label × Forest Label) :=
  childSum Y b (index b u.1) u.2

def sumAt (b : Bool) (Y : Forest Label → ℝ) := sideAt b Y ∘ split

lemma side_meas (b : Bool) (m : Measurable Y) : Measurable (sideAt b Y) :=
  measurable_from_prod_countable_right fun l => measurable_sum b (index b l) m

lemma sum_meas (b : Bool) (m : Measurable Y) : Measurable (sumAt b Y) :=
  (side_meas b m).comp ((measurable_pi_apply 0).prodMk (measurable_readAt Nat.succ))

def sideCost (D : ℝ≥0) (b : Bool) (p : ℕ) :=
  if b then budget D p 0 else budget D 0 p

lemma side_nn (D : ℝ≥0) (b : Bool) (p : ℕ) : 0 ≤ sideCost D b p := by
  cases b <;> exact budget_nn _ _ _

lemma sum_norm {D : ℝ≥0} (cap : P.d ≤ D) (hp : 1 ≤ p)
    (b : Bool) (m : Measurable Y) (k : MemLp Y p P.env) :
    MemLp (sumAt b Y) p P.env ∧ lpNorm (sumAt b Y) p P.env ≤
      (sideCost D b p+1) * lpNorm Y p P.env := by
  have z : p ≠ 0 := by omega
  have h : Integrable (fun l => (index b l : ℝ)^p) P.law ∧
      (∫ l, (index b l : ℝ)^p ∂P.law) ≤ sideCost D b p := by
    cases b
    · simpa [index,sideCost] using P.count_moments cap 0 p
    · simpa [index,sideCost] using P.count_moments cap p 0
  have c (l) := P.sum_bound hp m k b (index b l)
  have i : Integrable (fun u => |sideAt b Y u|^p) (P.law.prod P.env) := by
    have v := side_meas b m
    refine (integrable_prod_iff (by fun_prop)).mpr ⟨.of_forall fun l => (c l).1,?_⟩
    refine (h.1.mul_const (lpNorm Y p P.env^p)).mono'
      (measurable_of_countable _).aestronglyMeasurable (.of_forall fun l => ?_)
    simp only [Real.norm_eq_abs,abs_pow,abs_abs]
    rw [abs_of_nonneg (integral_nonneg fun _ => by positivity)]
    exact (c l).2
  have u := memLp_of_pow z (side_meas b m) i
  have bp := side_nn D b p
  refine ⟨u.comp_measurePreserving (root P.law),le_of_pow_le_pow_left₀ z
    (mul_nonneg (by positivity) lpNorm_nonneg) ?_⟩
  rw [sumAt,← toReal_eLpNorm,eLpNorm_comp_measurePreserving u.aestronglyMeasurable (root P.law),
    toReal_eLpNorm,lpNorm_pow z u.aestronglyMeasurable,integral_prod _ i,mul_pow]
  refine (integral_mono i.integral_prod_left (h.1.mul_const _) (fun l => (c l).2)).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (h.2.trans ((le_add_of_nonneg_right zero_le_one).trans
    (le_self_pow₀ (by linarith) z))) (pow_nonneg lpNorm_nonneg _)

lemma sum_congr (b : Bool) {Z : Forest Label → ℝ} (e : Y =ᵐ[P.env] Z) :
    sumAt b Y =ᵐ[P.env] sumAt b Z := by
  have u := (readAt_preserving P.law Nat.succ_injective).quasiMeasurePreserving.ae
    (ae_all_iff.mpr fun i => (child_preserving P.law b i).quasiMeasurePreserving.ae e)
  filter_upwards [u] with w h
  simp only [sumAt,Function.comp_apply,sideAt,childSum,split]
  exact Finset.sum_congr rfl fun i _ => h i

lemma sum_sub (b : Bool) (Y Z : Forest Label → ℝ) :
    sumAt b (Y-Z) = sumAt b Y - sumAt b Z := by
  ext
  simp [sumAt,sideAt,childSum,sum_sub_distrib]

lemma sum_smul (b : Bool) (r : ℝ) (Y : Forest Label → ℝ) :
    sumAt b (r • Y) = r • sumAt b Y := by
  ext
  simp [sumAt,sideAt,childSum,mul_sum]

end SparseLaw.Slightly.ConditionalJet.Parameters
