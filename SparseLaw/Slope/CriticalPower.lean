module

public import SparseLaw.Slope.CriticalDelete
public import SparseLaw.Slope.CriticalGap

@[expose] public section


/-! # Two powers at a common truncation

Keep the positive numerator in every source term. Independence then
pays a second survival factor, which offsets the vanishing contraction
margin as the degree decreases to one.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
open Power PoissonLaw Survival Stationary

namespace Power
variable {q r c M u v : ℝ}

lemma top_live (hq : 0 < q) (hr : 0 < r) (hm : 0 ≤ M) (hc : 0 < c) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    T 1 r M (message q (u,v)) ≤
      (Ioi c).indicator (fun _ => (1/c)^r) u * (Ioi 0).indicator (fun _ => (1:ℝ)) v +
      (Iic c).indicator (fun _ => (1:ℝ)) u * T q r M v := by
  rcases hv.eq_or_lt with e|p
  · simp [← e,message,zero hr.ne' hm]
  rw [indicator_of_mem (show v ∈ Ioi 0 from p),mul_one]
  rcases le_or_gt u c with h|h
  · rw [indicator_of_notMem (notMem_Ioi.mpr h),zero_add,
      indicator_of_mem (show u ∈ Iic c from h),one_mul]
    have a : 0 ≤ message q (u,v) := div_nonneg hv (by positivity)
    simp only [T,div_one]
    exact min_le_min (Real.rpow_le_rpow a (div_le_div_of_nonneg_left hv hq
      (le_add_of_nonneg_right (mul_nonneg hu hv))) hr.le) le_rfl
  have k := upper hq hr hm hc hu hv
  simpa [h,not_le.mpr h] using k

lemma bottom_live (hq : 0 < q) (hr : 0 < r) (h1 : r ≤ 1) (hm : 0 ≤ M)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    T 1 (-r) M (message q (u,v)) ≤
      T 1 r M u * (Ioi 0).indicator (fun _ => (1:ℝ)) v + T q (-r) M v := by
  rcases hv.eq_or_lt with e|p
  · simp [← e,message,zero (neg_ne_zero.mpr hr.ne') hm]
  rw [indicator_of_mem (show v ∈ Ioi 0 from p),mul_one]
  have pq : 0 < q + u*v := by positivity
  have eq : message q (u,v) = (u+q/v)⁻¹ := by
    change v/(q+u*v) = _
    field_simp
    ring
  rw [eq,T,T,T,div_one,div_one,Real.rpow_neg (by positivity),Real.inv_rpow (by positivity),
    inv_inv,Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity),inv_div]
  have e := Real.rpow_add_le_add_rpow hu (div_nonneg hq.le p.le) hr.le h1
  have l : 0 ≤ (q/v)^r := by positivity
  have a := Real.rpow_nonneg hu r
  grind

end Power

namespace Base
variable (b : Base) {s c M r δ D : ℝ} {z : RealLaw}

lemma live_top (H : Split s b.a z) (hc : 0 < c) (hr : 0 < r) (h1 : r ≤ 1) (hδ : 0 < δ)
    (L : b.inputs.real (Iic c)*b.multiplier b.q r ≤ 1-δ*s) (hm : 0 ≤ M) :
    (∫ x, T 1 r M x ∂b.a.law) ≤ s*((1/c)^r/δ) := by
  let K := (1/c)^r
  have k0 : 0 ≤ K := by unfold K; positivity
  have i := (integrable_const (μ := b.inputs) K).indicator (s := Ioi c) measurableSet_Ioi
  have j := (integrable_const (μ := b.inputs) (1:ℝ)).indicator (s := Ioi 0) measurableSet_Ioi
  have t := (integrable_const (μ := b.inputs) (1:ℝ)).indicator (s := Iic c) measurableSet_Iic
  have y := Power.int b.sum_nn b.hq r hm
  obtain ⟨m,e⟩ := b.via_pair r hm
  have w := integral_mono_ae m ((i.mul_prod j).add (t.mul_prod y))
    (b.nn.mono fun _ h => top_live b.hq hr hm hc h.1 h.2)
  rw [e,pair,integral_add' (i.mul_prod j) (t.mul_prod y),integral_prod_mul,integral_prod_mul,
    integral_indicator_const _ measurableSet_Ioi,integral_indicator_const _ measurableSet_Ioi,
    integral_indicator_const _ measurableSet_Iic,b.active_sum H,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one] at w
  let A := ∫ x, T 1 r M x ∂b.a.law
  have a : 0 ≤ A := integral_nonneg_of_ae (b.law.nonneg.mono fun _ h => nonneg one_pos hm h)
  have B := (mul_le_mul_of_nonneg_left (b.all_inputs b.hq h1 hr.ne' hm)
    (measureReal_nonneg (μ := b.inputs) (s := Iic c)))
  have k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (b.input_tail H hc) k0) H.pos.le
  change A ≤ s*(K/δ)
  rw [← mul_div_assoc,le_div_iff₀ hδ]
  apply le_of_mul_le_mul_left _ H.pos
  linarith only [w,B,k,mul_le_mul_of_nonneg_right L a]

lemma live_bottom (H : Split s b.a z) (hc : 0 < c) (hr : 0 < r) (h1 : r ≤ 1)
    (hδ : 0 < δ) (d2 : (b.d:ℝ) ≤ D) (p : b.q ≤ 1)
    (L : b.inputs.real (Iic c)*b.multiplier b.q r ≤ 1-δ*s)
    (J : b.inputs.real (Iic c)*b.multiplier b.q (-r) ≤ 1-δ*s) (hm : 0 ≤ M) :
    (∫ x, T 1 (-r) M x ∂b.a.law) ≤ s*((D*((1/c)^r/δ)+D*(1/c)^r)/δ) := by
  let K := (1/c)^r
  have k0 : 0 ≤ K := by unfold K; positivity
  have i := Power.int b.sum_nn one_pos r hm
  have j := (integrable_const (μ := b.inputs) (1:ℝ)).indicator (s := Ioi 0) measurableSet_Ioi
  have t := (Power.int b.sum_nn b.hq (-r) hm).comp_snd b.inputs
  obtain ⟨m,e⟩ := b.via_pair (-r) hm
  have w := integral_mono_ae m ((i.mul_prod j).add t)
    (b.nn.mono fun _ h => bottom_live b.hq hr h1 hm h.1 h.2)
  rw [e,pair,integral_add' (i.mul_prod j) t,integral_prod_mul,integral_indicator_const _ measurableSet_Ioi,
    b.active_sum H,smul_eq_mul,mul_one,integral_fun_snd,probReal_univ,one_smul] at w
  have v : b.multiplier 1 r ≤ D := by
    have x : (1/((b.d:ℝ)*1))^r ≤ 1 := Real.rpow_le_one (by have := b.dp; positivity)
      (by rw [mul_one]; exact (div_le_one b.dp).mpr b.hd.le) hr.le
    rw [multiplier,gain,max_eq_left x,mul_one]; exact d2
  have U := (b.all_inputs one_pos h1 hr.ne' hm).trans (mul_le_mul
    v (b.live_top H hc hr h1 hδ L hm)
    (integral_nonneg_of_ae (b.law.nonneg.mono fun _ h => nonneg one_pos hm h)) (b.dp.le.trans d2))
  have y := b.reciprocal_deleted H hc hr hm
  have B := mul_le_mul_of_nonneg_left (mul_le_mul d2
    (Real.rpow_le_rpow (div_nonneg b.hq.le hc.le) (div_le_div_of_nonneg_right p hc.le) hr.le)
    (Real.rpow_nonneg (div_nonneg b.hq.le hc.le) _) (b.dp.le.trans d2)) (sq_nonneg s)
  let A := ∫ x, T 1 (-r) M x ∂b.a.law
  have a : 0 ≤ A := integral_nonneg_of_ae (b.law.nonneg.mono fun _ h => nonneg one_pos hm h)
  change A ≤ s*((D*(K/δ)+D*K)/δ)
  rw [← mul_div_assoc,le_div_iff₀ hδ]
  apply le_of_mul_le_mul_left _ H.pos
  linarith only [w,y,B,mul_le_mul_of_nonneg_right U H.pos.le,mul_le_mul_of_nonneg_right J a]

end Base
end SparseLaw.Slope.LogInsert
