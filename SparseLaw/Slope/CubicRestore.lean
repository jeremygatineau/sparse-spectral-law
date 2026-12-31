module

public import SparseLaw.Slope.CubicWeight

@[expose] public section


/-! # The critical insertion equation with the independent length in place -/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Cubic
open Slightly
variable {a : ℝ} {ν : Measure ℝ≥0∞} [IsProbabilityMeasure ν]

lemma growth_int (t : ℝ) :
    Integrable (fun s => weight ν (log (exp (a/3*s)*t))) expo := by
  refine .of_bound ((weight ν).continuous.measurable.comp (by fun_prop :
    Measurable (fun s => log (exp (a/3*s)*t)))).aestronglyMeasurable ‖weight ν‖ ?_
  exact .of_forall fun _ => (weight ν).norm_coe_le_norm _

lemma restore_pair (F : Fixed a ν) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    {n : ℕ} (p : n ≠ 0) (u : ℝ) :
    (∫ v, (data a ν).eval n (weight ν) u ((s,r),exp (a/3*v)) ∂expo) =
      ∫ y, atPair n (exp u) s r y.toReal ∂ν := by
  let A' := A 1 1 1 s r (exp u)
  let B' := B 1 1 1 s r (exp u)
  let c := same 1 1 1 s r (exp u) ^ n
  let b := cross 1 1 1 s r (exp u) ^ n
  have h : 0 < A' := by unfold A' A Q V; positivity
  have j : 0 ≤ B' := by unfold B' B Q V; positivity
  change (∫ v, c * weight ν (log (exp (a/3*v)*A')) +
    b * weight ν (log (exp (a/3*v)*B')) ∂expo) =
      ∫ y, c * kernel 1 A' y.toReal + b * kernel 1 B' y.toReal ∂ν
  rw [integral_add ((growth_int (ν := ν) (a := a) A').const_mul c)
    ((growth_int (ν := ν) (a := a) B').const_mul b),
    integral_add ((ikern h.le).const_mul c) ((ikern j).const_mul b),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,length F h]
  rcases hr.eq_or_lt with e|l
  · have z : b = 0 := by simp [b,cross,← e,p]
    simp [z,mean]
  · rw [length F (t := B') (by unfold B' B Q V; positivity)]
    rfl

lemma average (F : Fixed a ν) {n : ℕ} (p : n ≠ 0) (u : ℝ) :
    (data a ν).action n (weight ν) u = ∫ z, cubicAction n (exp u) z ∂ν.prod ν := by
  have h : ∀ᵐ y ∂ν, 0 < ENNReal.toReal y :=
    F.tame.ne.mono fun _ h => ENNReal.toReal_pos h.1 h.2
  have m : Measurable (cubicAction n (exp u)) := by
    unfold cubicAction atPair same cross kernel A B Q V; fun_prop
  have j {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
      Integrable (fun z => atPair n (exp u) s r z.toReal) ν := by
    refine .of_bound (by unfold atPair kernel; fun_prop) 2 ?_
    filter_upwards [h] with y hy
    obtain ⟨l,k⟩ := pair_bound (exp_pos u) hs hr hy n
    rwa [Real.norm_of_nonneg l]
  have i : Integrable (cubicAction n (exp u)) (ν.prod ν) := by
    refine .of_bound m.aestronglyMeasurable 3 ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with z hz
    have t : 0 ≤ z.1.toReal := ENNReal.toReal_nonneg
    obtain ⟨l,k⟩ := pair_bound (exp_pos u) t le_rfl hz n
    obtain ⟨a,b⟩ := pair_bound (exp_pos u) le_rfl t hz n
    rw [Real.norm_eq_abs,abs_le,cubicAction]
    constructor <;> linarith
  rw [action,integral_prod _ (ri n (weight ν) u),integral_prod _ i,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have t : 0 ≤ y.toReal := ENNReal.toReal_nonneg
  have k {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
      Integrable (fun v => (data a ν).eval n (weight ν) u ((s,r),exp (a/3*v))) expo := by
    refine .of_bound (((data a ν).meval _ _ _).comp
      (by fun_prop : Measurable fun v => ((s,r),exp (a/3*v)))).aestronglyMeasurable
        (‖weight ν‖ + ‖weight ν‖) ?_
    exact .of_forall fun v => (data a ν).eval_bound n (weight ν) u
      (z := ((s,r),exp (a/3*v))) hs hr
  simp only [reading,left,right,cubicAction]
  rw [integral_add (k t le_rfl) (k le_rfl t),restore_pair F t le_rfl p,
    restore_pair F le_rfl t p,integral_const_mul,integral_add (j t le_rfl) (j le_rfl t)]

def harmonic (F : Fixed a ν) : (data a ν).branch.Harmonic where
  H := weight ν
  pos := positive F
  eq u := by
    rw [Skipped.one,average F one_ne_zero]
    exact (cubic_harmonic F (exp_pos u)).1
  strict u := by
    rw [Skipped.two,average F (by decide : 2 ≠ (0:ℕ))]
    exact (cubic_harmonic F (exp_pos u)).2

end SparseLaw.Slope.LogInsert.Cubic
