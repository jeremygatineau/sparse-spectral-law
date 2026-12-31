module

public import SparseLaw.Slope.LogInsert
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section


/-! # The two endpoint multipliers for unshortened lists -/
open Filter Topology Set
noncomputable section
namespace SparseLaw.Slope.LogInsert
def W (M t : ℝ) := 1+M*(t/(1+t))

def kernelW (d q M t S U : ℝ) :=
  same d q 1 S U t * W M (A d q 1 S U t) +
    cross d q 1 S U t * W M (B d q 1 S U t)

variable {d q t S U M : ℝ} (hd : 0 < d) (hq : 0 < q) (hs : 0 ≤ S) (hu : 0 ≤ U)
  (ht : 0 < t) (hm : 0 ≤ M)

lemma W_zero (M : ℝ) : W M 0 = 1 := by simp [W]

lemma W_cont {t : ℝ} (ht : 0 ≤ t) (M : ℝ) : ContinuousAt (W M) t := by
  unfold W
  fun_prop (disch := positivity)

lemma W_top (M : ℝ) : Tendsto (W M) atTop (𝓝 (1+M)) := by
  have p := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ (1:ℝ)
    (show Tendsto id atTop atTop from tendsto_id)))
  have t := (p.const_sub 1).const_mul M |>.const_add 1
  simp only [sub_zero,mul_one] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply,id_eq,W]
  field_simp
  ring

lemma W_bounds (hm : 0 ≤ M) (ht : 0 ≤ t) : W M t ∈ Icc (1:ℝ) (1+M) :=
  ⟨le_add_of_nonneg_right (by positivity),add_le_add_right
    (mul_le_of_le_one_right hm ((div_le_one (by positivity)).mpr (by linarith))) _⟩

include hd hq hs hu ht hm in
lemma kernelW_bounds : kernelW d q M t S U ∈ Icc 0 (1+M) := by
  have a := W_bounds hm (show 0 ≤ A d q 1 S U t by unfold A Q V; positivity)
  have b := W_bounds hm (show 0 ≤ B d q 1 S U t by unfold B Q V; positivity)
  obtain ⟨i,j,e,k⟩ := weights hd hq zero_le_one hs hu ht
  refine ⟨add_nonneg (mul_nonneg i.le (zero_le_one.trans a.1))
    (mul_nonneg j (zero_le_one.trans b.1)),?_⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left a.2 i.le) (mul_le_mul_of_nonneg_left b.2 j)).trans ?_
  rw [← add_mul,e]
  exact mul_le_of_le_one_left (by positivity) k

include hd hq hs hu in
lemma kernelW_zero (M : ℝ) :
    Tendsto (fun t => kernelW d q M t S U) (𝓝[>] 0) (𝓝 (if S = 0 then 1 else 0)) := by
  rcases hs.eq_or_lt with e|s
  · subst S
    let f (x : ℝ) := q/(q+U*(x/d))*W M (A d q 1 0 U x) +
      cross d q 1 0 U x * W M (B d q 1 0 U x)
    have c : ContinuousAt f 0 := by
      unfold f W A B cross Q V
      fun_prop (disch := first | positivity | simp; positivity)
    have l : f 0 = 1 := by simp [f,A,V,Q,cross,W,hq.ne']
    rw [ite_eq_left rfl,← l]
    refine (c.continuousWithinAt (s := Ioi 0)).tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (p : 0 < x)
    have e : same d q 1 0 U x = q/(q+U*(x/d)) := by unfold same Q V; field_simp; ring
    rw [kernelW,e]
  · have c : ContinuousAt (fun t => kernelW d q M t S U) 0 := by
      unfold kernelW W A B same cross Q V
      fun_prop (disch := first | positivity | simp; positivity)
    rw [ite_eq_right s.ne']
    simpa only [show kernelW d q M 0 S U = 0 by simp [kernelW,same,cross]] using
      (c.continuousWithinAt (s := Ioi 0)).tendsto

include hd hq hs hu in
lemma kernelW_top (M : ℝ) :
    Tendsto (fun t => kernelW d q M t S U) atTop (𝓝 (if U = 0 then 1+M else 1)) := by
  rcases hu.eq_or_lt with e|u
  · subst U
    let f (x : ℝ) := 1/(d*(S*x+1/d))
    have c : ContinuousAt f 0 := by unfold f; fun_prop (disch := first | positivity | simp; positivity)
    have h : Tendsto (fun t => f (t⁻¹)) atTop (𝓝 1) := by
      have e : f 0 = 1 := by unfold f; field_simp; ring
      rw [← e]
      exact c.tendsto.comp tendsto_inv_atTop_zero
    have l : Tendsto (fun t => (S+t/d)/q) atTop atTop :=
      (tendsto_atTop_add_const_left _ S ((show Tendsto id atTop atTop from tendsto_id).atTop_div_const hd)).atTop_div_const hq
    rw [ite_eq_left rfl,← one_mul (1+M)]
    refine (h.mul ((W_top M).comp l)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have e : same d q 1 S 0 t = f (t⁻¹) := by unfold same Q V f; field_simp; ring
    simp [kernelW,e,A,Q,V,cross]
  · let f (x : ℝ) := S*x+1/d
    let g (x : ℝ) := q*x+U*f x
    let r (x : ℝ) := q*x/(d*f x*g x)*W M (f x/g x) + U/(d*g x)*W M (U*x/g x)
    have c : ContinuousAt r 0 := by
      unfold r W g f
      fun_prop (disch := first | positivity | simp; positivity)
    have e : r 0 = 1 := by simp [r,f,g,W]; field_simp
    rw [ite_eq_right u.ne',← e]
    refine (c.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have f1 : f t⁻¹ = V d S t/t := by unfold f V; field_simp
    have g1 : g t⁻¹ = Q d q 1 S U t/t := by unfold g; rw [f1]; unfold Q; field_simp
    have V0 : 0 < V d S t := by unfold V; positivity
    have Q0 : 0 < Q d q 1 S U t := by unfold Q; positivity
    simp only [Function.comp_apply,r,f1,g1,kernelW,A,B,same,cross]
    congr 2
    · field_simp
    · congr 1; field_simp
    · field_simp
    · congr 1; field_simp

end SparseLaw.Slope.LogInsert
