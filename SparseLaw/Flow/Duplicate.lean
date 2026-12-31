module

public import SparseLaw.Flow.FieldBudget
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Duplicating a test on the Poisson star

On the event of two outgoing edges and one incoming edge, test the incoming
message against each outgoing message. The conditional probability is a
square, so its mean is at least the square of the original probability. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace SparseLaw.Flow
open Stationary.Tree

lemma slice_real {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set (Ω × Λ)} (ms : MeasurableSet s) :
    Integrable (fun u => ν.real {v | (u,v) ∈ s}) μ ∧
    (μ.prod ν).real s = ∫ u, ν.real {v | (u,v) ∈ s} ∂μ := by
  have i : Integrable (s.indicator (1 : Ω × Λ → ℝ)) (μ.prod ν) :=
    (integrable_const _).indicator ms
  have e (u : Ω) : (∫ v, s.indicator (1 : Ω × Λ → ℝ) (u,v) ∂ν) =
      ν.real {v | (u,v) ∈ s} := by
    exact integral_indicator_one (measurable_prodMk_left ms)
  constructor
  · simp_rw [← e]; exact i.integral_prod_left
  rw [← integral_indicator_one ms, integral_prod _ i]
  exact integral_congr_ae (.of_forall e)

variable {d : ℝ≥0} {s : Set Edge}

/-- The star carrying two copies, sharing the incoming half. -/
def twice (s : Set Edge) : Set Star :=
  {w | w.1.1 = 2 ∧ w.2.1 = 1 ∧ (w.2.2 0,w.1.2 0) ∈ s ∧ (w.2.2 0,w.1.2 1) ∈ s}

lemma twice_meas (ms : MeasurableSet s) : MeasurableSet (twice s) := by
  unfold twice
  exact (measurableSet_eq_fun (by fun_prop) measurable_const).inter
    ((measurableSet_eq_fun (by fun_prop) measurable_const).inter
      ((show Measurable (fun w : Star => (w.2.2 0,w.1.2 0)) by fun_prop) ms |>.inter
       ((show Measurable (fun w : Star => (w.2.2 0,w.1.2 1)) by fun_prop) ms)))

lemma degree_mass_pos (hd : 0 < (d : ℝ)) (n : ℕ) : 0 < (poissonMeasure d).real {n} := by
  rw [measureReal_def,poissonMeasure_singleton_eq,ENNReal.toReal_ofReal]
  · unfold poissonWeight; positivity
  · exact poissonWeight_nonneg

lemma list_pair (d : ℝ≥0) :
    MeasurePreserving (fun z : ℕ → Env => (z 0,z 1)) (lists d) (edges d) := by
  have ind : IndepFun (fun z : ℕ → Env => z 0) (fun z => z 1) (lists d) :=
    (indep_readAt (poisson d) (f := fun _ => 0) (g := fun _ => 1)
      (by simp)).comp (measurable_pi_apply 0) (measurable_pi_apply 0)
  refine ⟨by fun_prop,?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (measurable_pi_apply 1).aemeasurable).mp ind]
  exact congrArg₂ Measure.prod (infinitePi_eval _ 0) (infinitePi_eval _ 1)

private lemma twice_slice (ms : MeasurableSet s) (v : Side) :
    (sides d).real {u | (u,v) ∈ twice s} =
    ({1} : Set ℕ).indicator (1 : ℕ → ℝ) v.1 *
      ((poissonMeasure d).real {2} * (poisson d).real {y | (v.2 0,y) ∈ s}^2) := by
  by_cases h : v.1 = 1
  · let t := {y | (v.2 0,y) ∈ s}
    have mt : MeasurableSet t := measurable_prodMk_left ms
    have E : {u | (u,v) ∈ twice s} = ({2} : Set ℕ) ×ˢ
        ((fun z : ℕ → Env => (z 0,z 1)) ⁻¹' (t ×ˢ t)) := by
      ext u; simp [twice,h,t]
    rw [E, measureReal_prod_prod, measureReal_def (μ := lists d),
      (list_pair d).measure_preimage (mt.prod mt).nullMeasurableSet, ← measureReal_def,
      measureReal_prod_prod, indicator_of_mem (mem_singleton_iff.mpr h), Pi.one_apply,one_mul,sq]
  · simp [twice,h]

theorem twice_lower (ms : MeasurableSet s) (d : ℝ≥0) :
    (poissonMeasure d).real {1} * ((poissonMeasure d).real {2} * (edges d).real s ^ 2) ≤
      (roots d).real (twice s) := by
  have P : MeasurePreserving Prod.swap (roots d) (roots d) := ⟨measurable_swap,Measure.prod_swap⟩
  have R := slice_real (μ := sides d) (ν := sides d) (measurable_swap (twice_meas ms))
  rw [measureReal_def, P.measure_preimage (twice_meas ms).nullMeasurableSet, ← measureReal_def] at R
  change _ ∧ _ = ∫ v, (sides d).real {u | (u,v) ∈ twice s} ∂sides d at R
  rw [R.2]
  simp_rw [twice_slice ms]
  let f := fun u => (poisson d).real {v | (u,v) ∈ s}
  rw [integral_prod_mul (μ := poissonMeasure d) (ν := lists d)
    (({1} : Set ℕ).indicator (1 : ℕ → ℝ)) (fun z => (poissonMeasure d).real {2} * f (z 0)^2),
    integral_indicator_one (measurableSet_singleton _), integral_const_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg) measureReal_nonneg
  have H := slice_real (μ := poisson d) (ν := poisson d) ms
  have Q : MeasurePreserving (fun z : ℕ → Env => z 0) (lists d) (poisson d) :=
    ⟨measurable_pi_apply 0,infinitePi_eval _ 0⟩
  have I : Integrable f (poisson d) := H.1
  have J : Integrable (fun u => f u ^ 2) (poisson d) := by
    refine .of_bound (I.aestronglyMeasurable.pow 2) 1 (.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ measureReal_nonneg measureReal_le_one
  rw [← integral_map (μ := lists d) (f := fun u => f u ^ 2) Q.measurable.aemeasurable
    (by rw [Q.map_eq]; exact J.aestronglyMeasurable),Q.map_eq]
  let a := (edges d).real s
  have L := integral_mono ((I.const_mul (2*a)).sub (integrable_const (a^2))) J
    (show (fun u => 2*a*f u-a^2) ≤ fun u => f u^2 from fun u => by nlinarith [sq_nonneg (a-f u)])
  simp only [Pi.sub_apply] at L
  rw [integral_sub (I.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ,one_smul,show (∫ u, f u ∂poisson d) = a from H.2.symm] at L
  change a^2 ≤ _
  linarith
end SparseLaw.Flow
