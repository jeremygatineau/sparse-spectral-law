module

public import SparseLaw.Slope.ConditionalJetLabels
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The residual Poisson pair and independent geometric length

The pair law is conditioned only once, after deleting the empty
numerator and the single continuing child. In particular the two
counts within one label are generally dependent.
-/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet
open PoissonMoments

structure Parameters where
  d : ℝ
  s : ℝ
  hd : 1 < d
  hs : 0 < s
  eq : s = 1 - Real.exp (-(d*s))

namespace Parameters
variable (P : Parameters)

def r := skipProb P.d P.s
def intensity : ℝ≥0 := ⟨P.d*P.s,mul_nonneg (zero_lt_one.trans P.hd).le P.hs.le⟩
def mass := P.s*(1-P.r)
def count (z : ℕ × ℕ) :=
  if z.1 = 0 ∨ z = (1,0) then 0 else
    poissonWeight P.intensity z.1 * poissonWeight P.intensity z.2 / P.mass

def length (j : ℕ) := (1-P.r)*P.r^j

lemma dp : 0 < P.d := zero_lt_one.trans P.hd
lemma rp : 0 ≤ P.r := mul_nonneg P.dp.le (sq_nonneg _)
lemma lt : P.r < 1 := (extinction_margin P.hd P.hs P.eq).2.1
lemma mp : 0 < P.mass := mul_pos P.hs (sub_pos.mpr P.lt)
lemma first : poissonWeight P.intensity 0 = 1-P.s := by
  simp only [poissonWeight,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
  change Real.exp (-(P.d*P.s)) = _
  linarith only [P.eq]
lemma single : poissonWeight P.intensity 1 * poissonWeight P.intensity 0 = P.s*P.r := by
  rw [P.first]
  simp only [poissonWeight,pow_one,Nat.factorial_one,Nat.cast_one,div_one,show (P.intensity:ℝ) = P.d*P.s from rfl,r,skipProb]
  rw [show Real.exp (-(P.d*P.s)) = 1-P.s by linarith only [P.eq]]
  ring

lemma count_nn : 0 ≤ P.count := by
  intro z
  change 0 ≤ P.count z
  unfold count
  split
  · exact le_rfl
  exact div_nonneg (mul_nonneg poissonWeight_nonneg poissonWeight_nonneg) P.mp.le

lemma length_nn : 0 ≤ P.length := fun j => mul_nonneg (sub_pos.mpr P.lt).le (pow_nonneg P.rp j)

lemma length_sum : HasSum P.length 1 := by
  have h := (hasSum_geometric_of_lt_one P.rp P.lt).mul_left (1-P.r)
  rwa [mul_inv_cancel₀ (sub_pos.mpr P.lt).ne'] at h

lemma product {I J : Type*} {f : I → ℝ} {g : J → ℝ} {x y : ℝ}
    (a : HasSum f x) (b : HasSum g y) (p : 0 ≤ f) (q : 0 ≤ g) :
    HasSum (fun z : I × J => f z.1*g z.2) (x*y) :=
  a.mul b (a.summable.mul_of_nonneg b.summable p q)

lemma weighted_count {f : ℕ → ℝ} {v : ℝ} (p : ∀ i, 0 ≤ f i)
    (h : HasSum (fun i => poissonWeight P.intensity i * f i) v) :
    HasSum (fun z : ℕ × ℕ => P.count z * f z.1)
      ((v - (1-P.s)*f 0 - P.s*P.r*f 1) / P.mass) := by
  have t := hasSum_poissonWeight P.intensity
  have t₀ : 0 ≤ poissonWeight P.intensity := fun _ => poissonWeight_nonneg
  have a := product h t (fun i => mul_nonneg poissonWeight_nonneg (p i)) t₀
  have b := product (hasSum_ite_eq (0:ℕ) ((1-P.s)*f 0)) t
    (by intro i; simp only [Pi.zero_apply]; split <;>
      simp [← P.first,mul_nonneg poissonWeight_nonneg (p 0)]) t₀
  have c := ((a.sub b).sub (hasSum_ite_eq (1,0) (P.s*P.r*f 1))).div_const P.mass
  simp only [mul_one] at c
  refine c.congr_fun ?_
  rintro ⟨i,j⟩
  by_cases u : i = 0
  · subst i
    simp [count,P.first]
  by_cases e : (i,j) = (1,0)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    simp [count,← P.single]
    ring
  simp only [count,u,e,false_or,ite_false,zero_mul,sub_zero]
  ring

theorem count_sum : HasSum P.count 1 := by
  have h := P.weighted_count (f := fun _ => 1) (fun _ => zero_le_one)
    (show HasSum (fun i => poissonWeight P.intensity i * 1) 1 by
      simpa using hasSum_poissonWeight P.intensity)
  rw [show (1 - (1-P.s)*1 - P.s*P.r*1) / P.mass = 1 by
    rw [div_eq_iff P.mp.ne']; unfold mass; ring] at h
  simpa using h

theorem count_mean : HasSum (fun z : ℕ × ℕ => P.count z * z.1)
    ((P.d-P.r)/(1-P.r)) := by
  have h := P.weighted_count (fun i => Nat.cast_nonneg i) (hasSum_count P.intensity)
  convert h using 1
  simp only [Nat.cast_zero,Nat.cast_one,show (P.intensity:ℝ) = P.d*P.s from rfl,mass]
  have t := P.hs
  have u := sub_pos.mpr P.lt
  field_simp
  ring

abbrev Index := (ℕ × ℕ) × ℕ
def prob (z : Index) := P.count z.1 * P.length z.2
def label (z : Index) : Label := (z.1.1,z.1.2,z.2)
def law : Measure Label := Measure.sum fun z : Index =>
  ENNReal.ofReal (P.prob z) • Measure.dirac (label z)

lemma nn (z) : 0 ≤ P.prob z := mul_nonneg (P.count_nn z.1) (P.length_nn z.2)
lemma total : HasSum P.prob 1 := by
  have h := product P.count_sum P.length_sum P.count_nn P.length_nn
  rw [one_mul] at h
  exact h

instance : IsProbabilityMeasure P.law := by
  constructor
  rw [law,Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg P.nn P.total.summable,P.total.tsum_eq,ENNReal.ofReal_one]

theorem expect {f : Label → ℝ} {v : ℝ} (p : ∀ z, 0 ≤ f z)
    (h : HasSum (fun z => P.prob z * f (label z)) v) :
    Mean P.law f v := by
  have i : Integrable f P.law := by
    refine integrable_sum_measure (fun z => (integrable_dirac (by simp)).smul_measure
      ENNReal.ofReal_ne_top) ?_
    simp only [integral_smul_measure,smul_eq_mul,integral_dirac,Real.norm_eq_abs,
      ENNReal.toReal_ofReal (P.nn _),abs_of_nonneg (p _)]
    exact h.summable
  refine ⟨i,?_⟩
  have e := hasSum_integral_measure (μ := fun z : Index =>
    ENNReal.ofReal (P.prob z) • Measure.dirac (label z)) i
  exact (e.congr_fun (fun z => by
    rw [integral_smul_measure,integral_dirac,smul_eq_mul,ENNReal.toReal_ofReal (P.nn z)])).unique h

def gain (w : ℝ) (l : Label) := (P.d*(1-P.s*w))⁻¹ ^ (l.2.2+1)

theorem coefficient {w : ℝ} (q : 1 ≤ P.d*(1-P.s*w)) (p : ℕ) :
    Mean P.law (fun l => P.gain w l ^ p * l.1) (purePower p P.d P.s w) := by
  have t := zero_lt_one.trans_le q
  apply P.expect (by intro z; unfold gain; positivity)
  let g (j : ℕ) := (P.d*(1-P.s*w))⁻¹ ^ (j+1)
  have a : Summable (fun j => P.length j * g j^p) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (P.length_nn j) (by unfold g; positivity))
      (fun j => mul_le_of_le_one_right (P.length_nn j) ?_) P.length_sum.summable
    exact pow_le_one₀ (by unfold g; positivity)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ q))
  have b := product P.count_mean a.hasSum
    (fun z => mul_nonneg (P.count_nn z) (Nat.cast_nonneg _))
    (fun j => mul_nonneg (P.length_nn j) (by unfold g; positivity))
  have E := (a.hasSum.mul_left ((P.d-P.r)/(1-P.r))).congr_fun
    (g := fun j => (P.d-P.r)/(1-P.r) * P.length j * g j^p) (fun j => by ring)
  rw [E.unique (purePower_sum P.rp P.lt q)] at b
  refine b.congr_fun fun z => ?_
  unfold prob label gain g
  ring

end Parameters
end SparseLaw.Slightly.ConditionalJet
