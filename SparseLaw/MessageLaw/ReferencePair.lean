module

public import SparseLaw.MessageLaw.ReferenceTests
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section
namespace SparseLaw.MessageLaw
open Stationary.Tree

namespace Reference

def Close (R : FiniteLaw) (μ : Measure ℝ) (ε : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Measurable f → (∀ x, 0 ≤ x → |f x| ≤ 1+x^2) →
    (∀ x y, 0 ≤ x → 0 ≤ y → |f x - f y| ≤ (1+x+y)*|x-y|) →
    |R.E f - ∫ x, f x ∂μ| ≤ ε

variable {R : FiniteLaw} {μ : Measure ℝ} {ε A B : ℝ}

lemma Close.scale (h : Close R μ ε) (hA : 0 < A)
    (f : ℝ → ℝ) (mf : Measurable f) (b : ∀ x, 0 ≤ x → |f x| ≤ A*(1+x^2))
    (lip : ∀ x y, 0 ≤ x → 0 ≤ y → |f x - f y| ≤ A*((1+x+y)*|x-y|)) :
    |R.E f - ∫ x, f x ∂μ| ≤ A*ε := by
  have e := h (fun x => f x/A) (by fun_prop) (fun x hx => by
    rw [abs_div, abs_of_pos hA, div_le_iff₀ hA, mul_comm]
    exact b x hx) (fun x y hx hy => by
      rw [← sub_div, abs_div, abs_of_pos hA, div_le_iff₀ hA, mul_comm]
      exact lip x y hx hy)
  have eq : R.E (fun x => f x/A) = R.E f / A := by
    simp only [div_eq_inv_mul, FiniteLaw.mul]
  rwa [eq, integral_div, ← sub_div, abs_div, abs_of_pos hA, div_le_iff₀ hA, mul_comm ε] at e

lemma pair [IsProbabilityMeasure μ] (h : Close R μ ε) (he : 0 ≤ ε)
    (nn : ∀ᵐ x ∂μ, 0 ≤ x) (ii : Integrable (fun x => x) μ) (im : (∫ x, x ∂μ) ≤ B)
    (four : R.E (fun s => s^4) ≤ B) (hb : 0 < B) (ha : 0 < A)
    {F : ℝ → ℝ → ℝ} (t : Test F A)
    (i : Integrable (fun p : ℝ × ℝ => F p.2 p.1) (μ.prod μ)) :
    |R.E (fun s => R.E (F s)) - ∫ p, F p.2 p.1 ∂μ.prod μ| ≤
      (A*(2+B) + A*(1+B))*ε := by
  let G := fun u => R.E (fun s => F s u)
  have mg : Measurable G := by
    obtain ⟨ι,_,w,x,_,_,_,r⟩ := R.rep
    simp only [G,r]
    exact Finset.measurable_fun_sum _ fun j _ => measurable_const.mul
      (t.meas.comp (measurable_id.prodMk (measurable_const (a := x j))))
  have bg : ∀ u, 0 ≤ u → |G u| ≤ A*(2+B) := by
    intro u hu
    refine (R.abs_le (g := fun s => A*(2+s^4)) (fun s hs =>
      (t.size s u hs hu).trans (mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (s^2-1)]) ha.le))).trans ?_
    rw [R.mul, R.add, R.const]
    gcongr
  have ig : Integrable G μ := .of_bound mg.aestronglyMeasurable (A*(2+B))
    (nn.mono fun u hu => by rw [Real.norm_eq_abs]; exact bg u hu)
  have first := h.scale (by positivity : 0 < A*(2+B)) G mg (fun u hu =>
    (bg u hu).trans (le_mul_of_one_le_right (by positivity) (by nlinarith))) (by
      intro u v hu hv
      unfold G
      rw [← R.sub]
      refine (R.abs_le (g := fun s => ((1+u+v)*|u-v|)*(A*(1+s^4))) fun s hs => by
        rw [mul_comm]; exact t.right s u v hs hu hv).trans ?_
      rw [R.mul, R.mul, R.add, R.const, mul_comm]
      gcongr
      linarith)
  rw [R.swap R F, integral_prod _ i, add_mul]
  refine (abs_sub_le _ (∫ u, G u ∂μ) _).trans (add_le_add first ?_)
  rw [← integral_sub ig i.integral_prod_left]
  refine abs_integral_le_integral_abs.trans ?_
  have iu : Integrable (fun u => 1+u) μ := (integrable_const (1:ℝ)).add ii
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    ((iu.const_mul A).mul_const ε) ?_).trans ?_
  · filter_upwards [nn] with u hu
    exact h.scale (by positivity : 0 < A*(1+u)) (fun s => F s u)
      (t.meas.comp (measurable_const.prodMk measurable_id))
      (fun s hs => (t.size s u hs hu).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha.le (by linarith)) (by positivity)))
      (fun s r hs hr => t.left s r u hs hr hu)
  · change (∫ u, A*(1+u)*ε ∂μ) ≤ _
    rw [integral_mul_const, integral_const_mul, integral_add (integrable_const _) ii,
      integral_const, probReal_univ, one_smul]
    gcongr

end Reference
end SparseLaw.MessageLaw
