module

public import SparseLaw.Slope.CornerUniform

@[expose] public section


/-! # A Lipschitz bound for F(x)/x controls the one-sided derivative -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner

theorem secant {F : ℝ → ℝ} {c a K r x : ℝ} (p : 0 < x) (l : x < r)
    (zero : F 0 = 0) (at_zero : HasDerivWithinAt F c (Ici 0) 0)
    (at_x : HasDerivAt F a x)
    (h : ∀ x ∈ Ioo 0 r, ∀ y ∈ Ioo 0 r, |F y/y-F x/x| ≤ K*|y-x|) :
    |a-c| ≤ 2*K*x := by
  rw [hasDerivWithinAt_iff_tendsto_slope,show Ici (0:ℝ) \ {0} = Ioi 0 by ext; simp] at at_zero
  have z : Tendsto (fun y => F y/y) (𝓝[>] 0) (𝓝 c) := by
    exact at_zero.congr fun y => by simp only [slope_def_field,zero,sub_zero]
  have i : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have v : |F x/x-c| ≤ K*x := by
    have e : Tendsto (fun y : ℝ => K*|x-y|) (𝓝[>] 0) (𝓝 (K*x)) := by
      simpa only [sub_zero,abs_of_pos p] using! (((tendsto_const_nhds (x := x)).sub i).abs.const_mul K)
    refine le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := F x/x)).sub z).abs e ?_
    filter_upwards [Ioo_mem_nhdsGT (p.trans l)] with y j using h y j x ⟨p,l⟩
  have w : |a-F x/x| ≤ K*x := by
    have t : Tendsto id (𝓝[≠] x) (𝓝 x) := nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto
      (at_x.tendsto_slope.sub (tendsto_const_nhds (x := F x/x))).abs (t.const_mul K) ?_
    filter_upwards [self_mem_nhdsWithin,t.eventually (isOpen_Ioo.mem_nhds (show x ∈ Ioo 0 r from
      ⟨p,l⟩))] with y (m : y ≠ x) j
    have e : 0 < y := j.1
    have u := sub_ne_zero.mpr m
    rw [slope_def_field,show (F y - F x)/(y-x)-F x/x = y*(F y/y-F x/x)/(y-x) by
      field_simp; ring,abs_div,abs_mul,abs_of_pos e,div_le_iff₀ (abs_pos.mpr u)]
    exact (mul_le_mul_of_nonneg_left (h x ⟨p,l⟩ y j) e.le).trans_eq (by simp; ring)
  exact (abs_sub_le _ _ _).trans ((add_le_add w v).trans_eq (by ring))

end SparseLaw.Slope.Survival.Corner
