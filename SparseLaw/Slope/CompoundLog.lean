module

public import SparseLaw.Slope.WindowComparison

@[expose] public section


/-! # A first absolute log moment survives Poisson summation

Use log zero equal to zero. Each additional nonnegative term costs
its absolute log plus log two, even if the preceding sum vanishes.
-/
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw LogInsert

lemma abs_log_mul (x y : ℝ) : |log (x*y)| ≤ |log x|+|log y| := by
  by_cases a : x = 0
  · simp [a]
  by_cases b : y = 0
  · simp [b]
  rw [Real.log_mul a b]
  exact abs_add_le _ _

lemma abs_log_div (x y : ℝ) : |log (x/y)| ≤ |log x|+|log y| := by
  simpa only [div_eq_mul_inv,Real.log_inv,abs_neg] using abs_log_mul x y⁻¹

lemma abs_log_add {x y : ℝ} (h : 0 ≤ x) (j : 0 ≤ y) :
    |log (x+y)| ≤ |log x| + |log y| + |log 2| := by
  rcases h.eq_or_lt with e | l
  · simp [← e]
  rcases j.eq_or_lt with e | r
  · simp [← e]
  have m := Cubic.log_sum (X := ENNReal.ofReal x) (Y := ENNReal.ofReal y)
    ⟨(ENNReal.ofReal_pos.mpr l).ne',ENNReal.ofReal_ne_top⟩
    ⟨(ENNReal.ofReal_pos.mpr r).ne',ENNReal.ofReal_ne_top⟩
  simpa only [Slightly.lg,ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal h,ENNReal.toReal_ofReal j] using m

variable {a : RealLaw} {d : ℝ≥0}

lemma input_logs {z : ℕ → ℝ} (p : ∀ i, 0 ≤ z i) (n : ℕ) :
    ‖log (inputSum d 0 n z)‖ ≤
      (∑ i ∈ Finset.range n, (|log (z i)|+|log 2|)) + |log d| := by
  simp only [inputSum,PoissonMoments.input,zero_add,Real.norm_eq_abs]
  refine (abs_log_div _ _).trans (add_le_add ?_ le_rfl)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact (abs_log_add (Finset.sum_nonneg (fun i _ => p i)) (p n)).trans
      (by rw [add_assoc]; exact add_le_add ih le_rfl)

theorem compound_log (r d : ℝ≥0) (p : ∀ᵐ x ∂a.law, 0 ≤ x)
    (l : Integrable log a.law) : Integrable log (compound r d 0 a).law := by
  let G := fun x : ℝ => |log x|+|log 2|
  let M := ∫ x, G x ∂a.law
  let W := fun n (z : ℕ → ℝ) => (∑ i ∈ Finset.range n, G (z i)) + |log d|
  have m : Measurable G := by unfold G; fun_prop
  have I : Integrable G a.law := l.abs.add (integrable_const _)
  have e (i : ℕ) : (iidLaw a).map (fun z => z i) = a.law := infinitePi_eval _ _
  have j (i : ℕ) : Integrable (fun z => G (z i)) (iidLaw a) :=
    (integrable_map_measure m.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).mp
      (by rw [e]; exact I)
  have k (i : ℕ) : (∫ z, G (z i) ∂iidLaw a) = M := by
    rw [← integral_map (measurable_pi_apply i).aemeasurable m.aestronglyMeasurable,e]
  have b (n : ℕ) : Integrable (W n) (iidLaw a) :=
    (integrable_finsetSum _ (fun i _ => j i)).add (integrable_const _)
  have h (n : ℕ) : (∫ z, W n z ∂iidLaw a) = n*M+|log d| := by
    unfold W
    rw [integral_add (integrable_finsetSum _ (fun i _ => j i)) (integrable_const _),
      integral_finsetSum _ (fun i _ => j i)]
    simp [k]
  have g : ∀ᵐ z ∂iidLaw a, ∀ i, 0 ≤ z i :=
    ae_all_iff.mpr fun i => ae_of_ae_map (measurable_pi_apply i).aemeasurable
      (p := fun x => 0 ≤ x) (by rw [e]; exact p)
  have y (n : ℕ) : Integrable (fun z => log (inputSum d 0 n z)) (iidLaw a) :=
    (b n).mono' (measurable_log.comp (measurable_inputSum d 0 n)).aestronglyMeasurable
      (g.mono fun _ m => input_logs m n)
  refine integrable_sum_measure (μ := block r d 0 a) (fun n =>
    ((integrable_map_measure measurable_log.aestronglyMeasurable
      (measurable_inputSum d 0 n).aemeasurable).mpr (y n)).smul_measure (measure_ne_top _ _)) ?_
  have t := ((PoissonMoments.hasSum_count r).mul_right M).add
    ((hasSum_poissonWeight r).mul_right |log d|)
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_ t.summable
  intro n
  rw [block,integral_smul_measure,smul_eq_mul,poissonMeasure_singleton_eq,
    ENNReal.toReal_ofReal poissonWeight_nonneg,
    integral_map (measurable_inputSum _ _ _).aemeasurable measurable_log.norm.aestronglyMeasurable]
  refine (mul_le_mul_of_nonneg_left (integral_mono_ae (y n).norm (b n)
    (g.mono fun _ m => input_logs m n)) poissonWeight_nonneg).trans_eq ?_
  rw [h]
  ring

end SparseLaw.Slope.Survival
