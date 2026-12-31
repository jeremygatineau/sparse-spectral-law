module

public import SparseLaw.Slope.PoissonDerivative

@[expose] public section


/-! # The same quadratic estimate on the critical face

The symmetric form gives half the difference of the two endpoint
derivatives as the quadratic coefficient. For either derivative the
two absolute branch weights add to at most one. The resulting 4/3
is the limiting value of the Poisson bound.
-/
open MeasureTheory Set Real
open scoped ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert

lemma Skipped.value_estimate (P : Skipped) {k : C1} (b : ‖k.val‖ ≤ 1) :
    ‖(P.branch.operator k).val‖ ≤ P.μ.real univ := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro v
  change ‖P.branch.L k.val v‖ ≤ _
  rw [P.signed]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq (by simp)
  filter_upwards [P.valid] with z l
  obtain ⟨i,j,r⟩ := P.range v l.1 l.2.1
  rw [Real.norm_eq_abs]
  refine (abs_sub _ _).trans ((add_le_add ?_ ?_).trans r)
  · rw [abs_mul,abs_of_nonneg i]
    exact mul_le_of_le_one_right i ((k.val.norm_coe_le_norm _).trans b)
  rw [abs_mul,abs_of_nonneg j]
  exact mul_le_of_le_one_right j ((k.val.norm_coe_le_norm _).trans b)

namespace Cubic
open Slightly Weak
variable (a : ℝ) (n : ℕ) {μ ν : Measure ℝ≥0∞} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma residual_mass (μ : Measure ℝ≥0∞) [IsProbabilityMeasure μ] :
    (data a μ).μ.real univ = 4/3 := by
  have h := (exact_pairs a μ).error zero_le_one (fun _ => 1) measurable_const
    (fun _ _ _ => abs_one.le)
  simp only [Skipped.twoCases,integral_const,smul_eq_mul,probReal_univ,
    mul_one,mul_zero,abs_nonpos_iff,sub_eq_zero] at h
  exact h.trans (by norm_num)

def moment (μ : Measure ℝ≥0∞) := ∫ x, |lg x| ∂μ

omit [IsProbabilityMeasure μ] in
lemma value_moment (P : Skipped) (h : Tame μ) (f : UnitTest n) :
    ‖eval f ((P.transport n).adjoint (input n μ))‖ ≤ P.μ.real univ * moment μ := by
  rw [input,Branch.Acts.evaluate _ (map_moment h.int),
    integral_map lg_meas.aemeasurable (anti_cont _).aestronglyMeasurable]
  refine (norm_integral_le_of_norm_le (h.int.abs.const_mul (P.μ.real univ)) ?_).trans_eq
    (integral_const_mul _ _)
  exact .of_forall fun x => (Segment.anti_le _ _).trans
    (mul_le_mul_of_nonneg_right (P.value_estimate (k := f.k) (f.k.val_le.trans f.unit.test_bound))
      (abs_nonneg _))

def directionAt (κ μ ν : Measure ℝ≥0∞) [IsProbabilityMeasure κ] :=
  ((data a κ).transport n).adjoint (input n ν-input n μ)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma direction_bound (κ : Measure ℝ≥0∞) [IsProbabilityMeasure κ] (h : Tame μ) (j : Tame ν) :
    ‖directionAt a n κ μ ν‖ ≤ 4/3*(moment μ+moment ν) := by
  have m (ρ : Measure ℝ≥0∞) : 0 ≤ moment ρ := integral_nonneg fun _ => abs_nonneg _
  apply Weak.norm_le (mul_nonneg (by norm_num) (add_nonneg (m μ) (m ν)))
  intro f
  rw [directionAt,map_sub,map_sub]
  refine ((norm_sub_le _ _).trans
    (add_le_add (value_moment n (data a κ) j f) (value_moment n (data a κ) h f))).trans_eq ?_
  rw [residual_mass]
  ring

theorem remainder (h : Tame μ) (j : Tame ν) {t : ℝ} (p : t ∈ Icc (0:ℝ) 1) :
    ‖input n (output a (between μ ν t)) - input n (output a μ) -
      t • directionAt a n μ μ ν‖ ≤ 4/3*(moment μ+moment ν)*t^2 := by
  let M := 4/3*(moment μ+moment ν)
  let D := directionAt a n μ μ ν
  let H := directionAt a n ν μ ν
  let X := input n (output a ν)-input n (output a μ)-D
  have v : (2:ℝ) • X = H-D := by
    apply Weak.ext
    intro f
    dsimp only [X,D,H,directionAt]
    simp only [map_smul,map_sub (eval f),smul_eq_mul]
    rw [output_eval a j,output_eval a h,direction a j j h,direction a j h h,exchange a _ μ ν]
    ring
  have b : ‖X‖ ≤ M := by
    have u := (norm_sub_le H D).trans
      (add_le_add (direction_bound a n ν h j) (direction_bound a n μ h j))
    rw [← v,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at u
    change 2*‖X‖ ≤ M+M at u
    linarith
  have e : input n (output a (between μ ν t)) = input n (output a μ) + t • D + t^2 • X :=
    quadratic a n h j p
  rw [e]
  change ‖_ - _ - t • D‖ ≤ M*t^2
  rw [show input n (output a μ)+t • D+t^2 • X-input n (output a μ)-t • D = t^2 • X by abel,
    norm_smul,Real.norm_of_nonneg (sq_nonneg _),mul_comm M]
  exact mul_le_mul_of_nonneg_left b (sq_nonneg _)

end Cubic
end SparseLaw.Slope.LogInsert
