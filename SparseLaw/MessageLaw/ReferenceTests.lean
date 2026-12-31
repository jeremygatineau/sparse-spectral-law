module

public import SparseLaw.MessageLaw.Approx
public import SparseLaw.MessageLaw.Kernel
public import SparseLaw.MessageLaw.Distance
public import SparseLaw.MessageLaw.Restore
public import SparseLaw.Tree.Realization
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section
namespace SparseLaw.MessageLaw
open Stationary.Tree

namespace Reference

structure Test (F : ℝ → ℝ → ℝ) (A : ℝ) : Prop where
  meas : Measurable (fun p : ℝ × ℝ => F p.2 p.1)
  size : ∀ s u, 0 ≤ s → 0 ≤ u → |F s u| ≤ A*(1+s^2)
  left : ∀ s t u, 0 ≤ s → 0 ≤ t → 0 ≤ u →
    |F s u - F t u| ≤ A*(1+u)*((1+s+t)*|s-t|)
  right : ∀ s u v, 0 ≤ s → 0 ≤ u → 0 ≤ v →
    |F s u - F s v| ≤ A*(1+s^4)*((1+u+v)*|u-v|)

def center (J : Jet) (x : ℝ) := J.val (max x 0) - J.val 0

lemma center_meas (J : Jet) : Measurable (center J) := by
  apply Continuous.measurable
  rw [continuous_iff_continuousAt]
  intro x
  exact ((J.first _ (le_max_right x 0)).continuousAt.comp (f := fun t : ℝ => max t 0)
    (show ContinuousAt (fun t : ℝ => max t 0) x by fun_prop)).sub continuousAt_const

lemma center_lip {J : Jet} (h : J.Bound 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |center J x - center J y| ≤ (1+x+y)*|x-y| := by
  have b := (convex_Icc (0:ℝ) (x+y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc 0 (x+y)) (f := J.val) (f' := J.slope) (C := 1+x+y)
    (fun z hz => (J.first z hz.1).hasDerivWithinAt)
    (fun z hz => by rw [Real.norm_eq_abs]; exact (h z hz.1).1.trans (by linarith [hz.2]))
    (show y ∈ Set.Icc 0 (x+y) from ⟨hy, by linarith⟩) ⟨hx, by linarith⟩
  simpa [center, max_eq_left hx, max_eq_left hy] using b

lemma center_size {J : Jet} (h : J.Bound 1) {x : ℝ} (hx : 0 ≤ x) :
    |center J x| ≤ (1+x)*x := by
  have z : center J 0 = 0 := by simp [center]
  simpa [z, abs_of_nonneg hx] using center_lip h hx (le_refl 0)

variable {q k s t u v : ℝ}

private lemma diff (hq : 0 < q) (hk : 1/q ≤ k) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : 0 ≤ u) : |out q s u - out q t u| ≤ k*|s-t| := by
  have e : out q s u - out q t u = q*(s-t)/((q+u*s)*(q+u*t)) := by
    unfold out
    field_simp
    ring
  rw [e, abs_div, abs_mul, abs_of_pos hq, abs_of_pos (by positivity : 0 < (q+u*s)*(q+u*t)),
    mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine le_trans ?_ hk
  rw [div_le_div_iff₀ (by positivity) hq, one_mul]
  gcongr <;> exact le_add_of_nonneg_right (by positivity)

private lemma other (hq : 0 < q) (hk : 1/q ≤ k) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hv : 0 ≤ v) : |out q s u - out q s v| ≤ (k*s)^2*|u-v| := by
  have e : out q s u - out q s v = out q s u * out q s v * (v-u) := by
    unfold out
    field_simp
    ring
  have b : s/q ≤ k*s := by simpa [div_eq_mul_inv, mul_comm] using
    mul_le_mul_of_nonneg_right hk hs
  rw [e, abs_mul, abs_of_nonneg (mul_nonneg (out_nonneg hq hs hu) (out_nonneg hq hs hv)),
    abs_sub_comm v, sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul ((out_le hq hs hu).trans b)
    ((out_le hq hs hv).trans b) (out_nonneg hq hs hv)
      ((out_nonneg hq hs hu).trans ((out_le hq hs hu).trans b))) (abs_nonneg _)


private lemma powers (_hs : 0 ≤ s) : s^2 + 2*s^3 ≤ 4*(1+s^4) := by
  nlinarith [sq_nonneg (s^2-1), sq_nonneg (s^2-s)]

lemma jet_test (hq : 0 < q) (hk : 1/q ≤ k) (h1 : 1 ≤ k) {J : Jet} (h : J.Bound 1) :
    Test (fun s u => center J (out q s u)) (4*k^3) := by
  have kp : 0 < k := by linarith
  have kb : k^2 ≤ 2*k^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg k)]
  have b : ∀ s u, 0 ≤ s → 0 ≤ u → out q s u ≤ k*s := fun s u hs hu =>
    (out_le hq hs hu).trans (by simpa [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_right hk hs)
  constructor
  · exact (center_meas J).comp (show Measurable (fun p : ℝ × ℝ => out q p.2 p.1) by
      unfold out; fun_prop)
  · intro s u hs hu
    have hn := out_nonneg hq hs hu
    refine (center_size h hn).trans ?_
    calc
      _ ≤ (k+k*s)*(k*s) := by gcongr <;> exact b _ _ hs hu
      _ = k^2*(s+s^2) := by ring
      _ ≤ 2*k^3*(2*(1+s^2)) := by gcongr; nlinarith [sq_nonneg (s-1)]
      _ = _ := by ring
  · intro s t u hs ht hu
    refine (center_lip h (out_nonneg hq hs hu) (out_nonneg hq ht hu)).trans ?_
    calc
      _ ≤ (k+k*s+k*t)*(k*|s-t|) := by
        gcongr <;> first | exact diff hq hk hs ht hu | exact b _ _ hs hu |
          exact b _ _ ht hu
      _ = k^2*((1+s+t)*|s-t|) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [mul_nonneg (pow_nonneg kp.le 3) hu]
  · intro s u v hs hu hv
    refine (center_lip h (out_nonneg hq hs hu) (out_nonneg hq hs hv)).trans ?_
    calc
      _ ≤ (k+k*s+k*s)*((k*s)^2*|u-v|) := by
        gcongr <;> first | exact other hq hk hs hu hv | exact b _ _ hs hu |
          exact b _ _ hs hv
      _ = k^3*(s^2+2*s^3)*|u-v| := by ring
      _ ≤ k^3*(4*(1+s^4))*((1+u+v)*|u-v|) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left (powers hs) (by positivity))
          _ (abs_nonneg _) (by positivity)
        exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)
      _ = _ := by ring

lemma radial_test (hq : 0 < q) (hk : 1/q ≤ k) (h1 : 1 ≤ k) :
    Test (fun s u => q/(q+u*s)) (4*k^3) := by
  have kp : 0 < k := by linarith
  have k3 : k ≤ k^3 := by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 3)
  have eq : ∀ s u, 0 ≤ s → 0 ≤ u → q/(q+u*s) = 1-u*out q s u := by
    intro s u hs hu
    unfold out
    field_simp
    ring
  have lip : ∀ s t u, 0 ≤ s → 0 ≤ t → 0 ≤ u →
      |q/(q+u*s) - q/(q+u*t)| ≤ k*u*|s-t| := by
    intro s t u hs ht hu
    rw [eq _ _ hs hu, eq _ _ ht hu, sub_sub_sub_cancel_left, abs_sub_comm,
      ← mul_sub, abs_mul, abs_of_nonneg hu, mul_comm k, mul_assoc]
    exact mul_le_mul_of_nonneg_left (diff hq hk hs ht hu) hu
  constructor
  · fun_prop
  · intro s u hs hu
    rw [abs_of_pos (by positivity)]
    exact (div_le_one_of_le₀ (by nlinarith) (by positivity)).trans
      (one_le_mul_of_one_le_of_one_le (by linarith) (by nlinarith))
  · intro s t u hs ht hu
    refine (lip s t u hs ht hu).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (show k*u ≤ 4*k^3*(1+u) by gcongr <;> linarith).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))
  · intro s u v hs hu hv
    rw [mul_comm u s, mul_comm v s]
    refine (lip u v s hu hv hs).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (by linarith))
    have : s ≤ 4*(1+s^4) := by nlinarith [sq_nonneg (s-1), sq_nonneg (s^2-1)]
    rw [mul_comm 4, mul_assoc]
    exact mul_le_mul k3 (by linarith) hs (by positivity)

end Reference
end SparseLaw.MessageLaw
