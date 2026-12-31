module

public import SparseLaw.Flow.TriangleField
public import SparseLaw.Flow.AtomCompare
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Mean comparison

At common regularizer the expected row comparison is bounded by the
difference of log prices. Both logarithmic charges cancel by reversal. -/
open MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section
namespace SparseLaw.Flow
open Stationary Stationary.Tree
variable {d : ℝ≥0} {q r η : ℝ} {x y : Env → ℝ}

private lemma antisymm_mean {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω × Ω → ℝ} (mf : Measurable f)
    (e : ∀ w, f w.swap = -f w) : (∫ w, f w ∂μ.prod μ) = 0 := by
  have M : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) := ⟨measurable_swap,Measure.prod_swap⟩
  have E := (integral_map (μ := μ.prod μ) M.measurable.aemeasurable mf.aestronglyMeasurable).symm
  rw [M.map_eq] at E
  change (∫ w, f w.swap ∂μ.prod μ) = _ at E
  simp only [e,integral_neg] at E
  linarith

@[fun_prop] lemma measurable_comparison (S : Solution d q η x) (T : Solution d r η y) :
    Measurable (comparison d q r η x y) := by
  have := S.meas
  have := T.meas
  have m : Measurable (charge d x y) := by unfold charge logDiff; fun_prop
  have := measurable_incident m
  unfold comparison logDiff
  fun_prop

private lemma chargeMean (S : Solution d q η x) (T : Solution d r η y)
    (ix : Integrable (fun u => log (x u)) (poisson d))
    (iy : Integrable (fun u => log (y u)) (poisson d)) :
    Integrable (incident (charge d x y)) (roots d) ∧
    (∫ w, incident (charge d x y) w ∂roots d) = 0 := by
  have mx := S.meas
  have my := T.meas
  have m : Measurable (charge d x y) := by unfold charge logDiff; fun_prop
  have L : Integrable (logDiff x y) (poisson d) := ix.sub iy
  have I : Integrable (charge d x y) (edges d) := by
    refine ((L.comp_snd (poisson d)).sub (L.comp_fst (poisson d))).bdd_mul (c := 1)
      ((measurable_occ mx).sub (measurable_occ my)).aestronglyMeasurable ?_
    filter_upwards [S.occ_mem,T.occ_mem] with e ⟨a,b⟩ ⟨c,f⟩
    rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith
  obtain ⟨i,E⟩ := integral_incident m I
  rw [antisymm_mean m (by intro w; simp only [charge,occ_swap,Prod.snd_swap,Prod.fst_swap]; ring),
    mul_zero] at E
  exact ⟨i,E⟩

private lemma rev_mean {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D F : Ω × Ω → ℝ} (M : Measurable D) (e : ∀ w, D w.swap = D w)
    (B : ∀ᵐ w ∂μ.prod μ, ‖D w‖ ≤ 1) (mF : Measurable F) (J : Integrable F (μ.prod μ)) (a : ℝ) :
    Integrable (fun w => D w * (a + (F w.swap - F w))) (μ.prod μ) ∧
    (∫ w, D w * (a + (F w.swap - F w)) ∂μ.prod μ) = (∫ w, D w ∂μ.prod μ)*a ∧
    (∫ w, D w * (a + (F w.swap - F w)) ∂μ.prod μ) ≤ |a| := by
  have P : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) := ⟨measurable_swap,Measure.prod_swap⟩
  have K : Integrable (fun w => D w * (F w.swap - F w)) (μ.prod μ) :=
    ((P.integrable_comp_of_integrable J).sub J).bdd_mul M.aestronglyMeasurable B
  have A : Integrable (fun w => D w * a) (μ.prod μ) :=
    (integrable_const a).bdd_mul M.aestronglyMeasurable B
  simp only [mul_add]
  refine ⟨A.add K,?_⟩
  rw [integral_add A K, antisymm_mean (μ := μ) (f := fun w => D w * (F w.swap - F w))
    (M.mul ((mF.comp measurable_swap).sub mF)) (by
      intro w; simp only [e,Prod.swap_swap]; ring),add_zero]
  refine ⟨integral_mul_const _ _,?_⟩
  refine (integral_mono_ae A (integrable_const |a|) ?_).trans (by simp)
  filter_upwards [B] with w h
  refine (le_abs_self _).trans ?_
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h

private lemma comparison_mean_full (S : Solution d q η x) (T : Solution d r η y)
    (ix : Integrable (fun u => log (x u)) (poisson d))
    (iy : Integrable (fun u => log (y u)) (poisson d)) :
    Integrable (comparison d q r η x y) (roots d) ∧
    (∫ w, comparison d q r η x y w ∂roots d) =
      (∫ w, diag d q η x w - diag d r η y w ∂roots d)*(log q-log r) ∧
    (∫ w, comparison d q r η x y w ∂roots d) ≤ |log q - log r| := by
  have mx := S.meas
  have my := T.meas
  obtain ⟨i,E⟩ := chargeMean S T ix iy
  have L : Integrable (logDiff x y) (poisson d) := ix.sub iy
  let D := fun w => diag d q η x w - diag d r η y w
  let F := fun w => logDiff x y (pack w)
  have M : Measurable D := (measurable_diag mx).sub (measurable_diag my)
  have B : ∀ᵐ w ∂roots d, ‖D w‖ ≤ 1 := by
    filter_upwards [S.diag_mem,T.diag_mem] with w ⟨a,b⟩ ⟨c,f⟩
    rw [Real.norm_eq_abs,abs_le]; unfold D; constructor <;> linarith
  have J : Integrable F (roots d) := (pack_preserving d).integrable_comp_of_integrable L
  have mF : Measurable F := by unfold F logDiff; fun_prop
  obtain ⟨K,H⟩ := rev_mean M (by intro w; simp only [D,diag_swap]) B mF J (log q - log r)
  refine ⟨K.add i,?_⟩
  unfold comparison
  rw [integral_add K i,E,add_zero]
  exact H

lemma comparison_mean (S : Solution d q η x) (T : Solution d r η y)
    (ix : Integrable (fun u => log (x u)) (poisson d))
    (iy : Integrable (fun u => log (y u)) (poisson d)) :
    Integrable (comparison d q r η x y) (roots d) ∧
    (∫ w, comparison d q r η x y w ∂roots d) ≤ |log q - log r| := by
  have m := comparison_mean_full S T ix iy
  exact ⟨m.1,m.2.2⟩

/-- At a common regularizer only the diagonal price contributes to the mean comparison. -/
theorem comparison_mean_eq (hd : 0 < (d:ℝ)) (hq : 0 < q) (hr : 0 < r) (he : 0 < η) :
    (∫ w, comparison d q r η (stationary d q η) (stationary d r η) w ∂roots d) =
      (regularized d q η - regularized d r η)*log (q/r) := by
  have S := stationary_solution hd hq he
  have T := stationary_solution hd hr he
  rw [(comparison_mean_full S T (log_int hd hq he) (log_int hd hr he)).2.1,
    integral_sub S.int_diag T.int_diag, integral_diag hd hq he, integral_diag hd hr he,
    log_div hq.ne' hr.ne']

end SparseLaw.Flow
