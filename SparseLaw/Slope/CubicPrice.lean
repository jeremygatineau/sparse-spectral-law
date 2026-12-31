module

public import SparseLaw.Slope.CubicDerivative
public import SparseLaw.Slope.PrimitiveSeparate

@[expose] public section


/-! # Change of the critical speed

The same length on both sides costs exactly |a−b|/3 after
integration. The midpoint identity puts the whole response on
the left side of the completed equation.
-/
open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Cubic
open Slightly Weak
variable {μ ν : Measure ℝ≥0∞} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b : ℝ} {n : ℕ}

lemma read_output (t : Tame μ) (f : UnitTest n) (a : ℝ) :
    eval f (input n (output a μ)) =
      ∫ z, anti f.k.val (lg (grow a z.1*z.2)) ∂expo.prod (mix μ) := by
  rw [input,centred (map_moment (output_moment a t)),
    integral_map lg_meas.aemeasurable (anti_cont _).aestronglyMeasurable]
  exact integral_map (step_meas (c := a)).aemeasurable
    ((anti_cont f.k.val).measurable.comp lg_meas).aestronglyMeasurable

lemma price_change (t : Tame μ) (n : ℕ) (a b : ℝ) :
    ‖input n (output b μ)-input n (output a μ)‖ ≤ |b-a|/3 := by
  apply Weak.norm_le (by positivity)
  intro f
  have i (d : ℝ) : Integrable (fun z => anti f.k.val (lg (grow d z.1*z.2))) (expo.prod (mix μ)) :=
    (full_moment d t).abs.mono' ((anti_cont _).measurable.comp
      (lg_meas.comp step_meas)).aestronglyMeasurable (.of_forall fun _ => f.zero _)
  rw [map_sub,read_output t f b,read_output t f a,← integral_sub (i b) (i a)]
  let g := fun z : ℝ × ℝ≥0∞ => |b-a|/3 * |z.1|
  have j : Integrable g (expo.prod (mix μ)) :=
    (mean_length.1.abs.comp_fst (mix μ)).const_mul _
  have e : (∫ z, g z ∂expo.prod (mix μ)) = |b-a|/3 := by
    rw [integral_prod _ j]
    simp [g,integral_const_mul,mean_length.2]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae ((i b).sub (i a)).norm j ?_).trans_eq e)
  refine .of_forall fun z => (f.bound _ _).trans ?_
  by_cases l : z.2 = 0
  · simp [l,g]; positivity
  by_cases u : z.2 = ∞
  · simp [u,ENNReal.mul_top grow_ne_zero,g]; positivity
  rw [lg_grow l u,lg_grow l u,add_sub_add_right_eq_sub,← sub_mul,← sub_div,
      abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)]

theorem log_comparison {C : ℕ → ℝ} (p : 0 < C n) (h : Fixed a μ) (j : Fixed b ν)
    (r : (data b (mid μ ν)).Dual C) :
    ‖input n ν-input n μ‖ ≤ C n*(|b-a|/3) := by
  have eq : ((data b (mid μ ν)).transport n).along 1 (input n ν-input n μ) =
      input n (output b μ)-input n (output a μ) := by
    change input n ν-input n μ - (1:ℝ) •
      ((data b (mid μ ν)).transport n).adjoint (input n ν-input n μ) = _
    rw [one_smul,← secant b n h.tame j.tame,show output b ν = ν from j.eq,
      show output a μ = μ from h.eq]
    abel
  have v := (r n 1 ⟨zero_le_one,le_rfl⟩).2 (input n ν-input n μ)
  rw [eq] at v
  exact v.trans (mul_le_mul_of_nonneg_left (price_change h.tame n a b) p.le)

end SparseLaw.Slope.LogInsert.Cubic
