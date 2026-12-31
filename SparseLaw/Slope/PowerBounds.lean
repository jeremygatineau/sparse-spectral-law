module

public import SparseLaw.Slope.Absorption
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Two-sided small moments at every fixed stationary law -/
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
open Power PoissonLaw Survival Stationary
namespace Power

variable {q r M c u v : ℝ}

lemma upper (hq : 0 < q) (hr : 0 < r) (_hm : 0 ≤ M) (hc : 0 < c) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    T 1 r M (message q (u,v)) ≤ (1/c)^r + (Icc 0 c).indicator (fun _ => (1:ℝ)) u * T q r M v := by
  have pq : 0 < q + u*v := by positivity
  have h : 0 ≤ message q (u,v) := div_nonneg hv pq.le
  by_cases l : u ≤ c
  · rw [indicator_of_mem (show u ∈ Icc 0 c from ⟨hu,l⟩),one_mul]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    simp only [T,div_one]
    exact min_le_min (Real.rpow_le_rpow h (div_le_div_of_nonneg_left hv hq
      (le_add_of_nonneg_right (mul_nonneg hu hv))) hr.le) le_rfl
  rw [indicator_of_notMem (show u ∉ Icc 0 c from fun e => l e.2),zero_mul,add_zero,T,div_one]
  refine (min_le_left _ _).trans (Real.rpow_le_rpow h ?_ hr.le)
  change v/(q+u*v) ≤ 1/c
  rw [div_le_div_iff₀ pq hc]
  nlinarith

lemma lower (hq : 0 < q) (hr : 0 < r) (h1 : r ≤ 1) (hm : 0 ≤ M) (hc : 0 < c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    T 1 (-r) M (message q (u,v)) ≤ (q/c)^r + T 1 r M u +
      (Icc 0 c).indicator (T q (-r) M) v := by
  have k : 0 ≤ (Icc 0 c).indicator (T q (-r) M) v :=
    indicator_nonneg (fun _ (j : _ ∈ Icc 0 c) => nonneg hq hm j.1) _
  have i := nonneg (r := r) one_pos hm hu
  rcases hv.eq_or_lt with e|p
  · rw [← e] at k ⊢
    simp only [message,zero_div,zero (neg_ne_zero.mpr hr.ne') hm]
    positivity
  have pq : 0 < q + u*v := by positivity
  have eq : message q (u,v) = (u+q/v)⁻¹ := by
    change v/(q+u*v) = _
    field_simp
    ring
  have j : T 1 (-r) M (message q (u,v)) ≤ T 1 r M u + T q (-r) M v := by
    rw [eq,T,T,T,div_one,div_one,Real.rpow_neg (by positivity),Real.inv_rpow (by positivity),
      inv_inv,Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity),inv_div]
    have e := Real.rpow_add_le_add_rpow hu (div_nonneg hq.le p.le) hr.le h1
    have l : 0 ≤ (q/v)^r := by positivity
    have a := Real.rpow_nonneg hu r
    grind
  by_cases h : v ≤ c
  · rw [indicator_of_mem (show v ∈ Icc 0 c from ⟨p.le,h⟩),add_assoc]
    exact le_add_of_nonneg_of_le (by positivity) j
  rw [indicator_of_notMem (show v ∉ Icc 0 c from fun e => h e.2),add_zero,add_comm]
  refine j.trans (add_le_add le_rfl ?_)
  rw [T,Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity),inv_div]
  exact (min_le_left _ _).trans (Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left hq.le hc (le_of_not_ge h)) hr.le)

lemma untruncate {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : ∀ᵐ x ∂μ, 0 ≤ x)
    {C : ℝ} (l : ∀ M ≥ 0, (∫ x, T 1 r M x ∂μ) ≤ C) :
    Integrable (fun x => x^r) μ := by
  let f := fun n : ℕ => fun x => ENNReal.ofReal (T 1 r n x)
  have e (x : ℝ) : liminf (fun n => f n x) atTop = ENNReal.ofReal (x^r) := by
    apply Tendsto.liminf_eq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (x^r))]
      with n hn using by simp only [f,T,div_one,min_eq_left hn]
  refine ⟨by fun_prop,(hasFiniteIntegral_iff_ofReal
    (h.mono fun x hx => Real.rpow_nonneg hx r)).mpr ?_⟩
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C))
  calc
    _ = ∫⁻ x, liminf (fun n => f n x) atTop ∂μ := by simp only [e]
    _ ≤ liminf (fun n => ∫⁻ x, f n x ∂μ) atTop := lintegral_liminf_le fun n => (mt _ _ _).ennreal_ofReal
    _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun _ k => by
      obtain ⟨n,p⟩ := k.exists
      refine p.trans ?_
      unfold f
      rw [← ofReal_integral_eq_lintegral_ofReal (Power.int h one_pos r (Nat.cast_nonneg n))
        (h.mono fun x hx => nonneg one_pos (Nat.cast_nonneg n) hx)]
      exact ENNReal.ofReal_le_ofReal (l _ (Nat.cast_nonneg n))

end Power

namespace Base
variable (b : Base) {c M r : ℝ}

lemma via_pair (r : ℝ) (hm : 0 ≤ M) :
    Integrable (fun z => T 1 r M (message b.q z)) b.pair ∧
    (∫ z, T 1 r M (message b.q z) ∂b.pair) = ∫ x, T 1 r M x ∂b.a.law := by
  have h : b.pair.map (message b.q) = b.a.law := b.law.equation
  have m := (measurable_message b.q).aemeasurable (μ := b.pair)
  have i := Power.int b.law.nonneg one_pos r hm
  rw [← h] at i
  exact ⟨(integrable_map_measure i.1 m).mp i, (integral_map m i.1).symm.trans (by rw [h])⟩

lemma top_bound (hc : 0 < c) (hr : 0 < r) (h1 : r ≤ 1)
    (l : b.inputs.real (Icc 0 c) * b.multiplier b.q r < 1) (hm : 0 ≤ M) :
    (∫ x, T 1 r M x ∂b.a.law) ≤ (1/c)^r / (1-b.inputs.real (Icc 0 c)*b.multiplier b.q r) := by
  let S := Icc 0 c
  have i := (integrable_const (μ := b.inputs) (1:ℝ)).indicator (s := S) measurableSet_Icc
  have j := Power.int b.sum_nn b.hq r hm
  obtain ⟨m,e⟩ := b.via_pair r hm
  have h := integral_mono_ae m ((integrable_const ((1/c)^r)).add (i.mul_prod j))
    (b.nn.mono fun _ h => upper b.hq hr hm hc h.1 h.2)
  rw [e,pair,integral_add' (integrable_const _) (i.mul_prod j),integral_const,probReal_univ,one_smul,
    integral_prod_mul,integral_indicator_const _ (show MeasurableSet S from measurableSet_Icc),smul_eq_mul,mul_one] at h
  rw [le_div_iff₀ (sub_pos.mpr l)]
  linarith only [h,mul_le_mul_of_nonneg_left (b.all_inputs b.hq h1 hr.ne' hm)
    (measureReal_nonneg (μ := b.inputs) (s := Icc 0 c))]

lemma bottom_bound (hc : 0 < c) (hr : 0 < r) (h1 : r ≤ 1)
    (l : b.inputs.real (Icc 0 c) * b.multiplier b.q r < 1)
    (u : b.inputs.real (Icc 0 c) * b.multiplier b.q (-r) < 1) (hm : 0 ≤ M) :
    (∫ x, T 1 (-r) M x ∂b.a.law) ≤
      ((b.q/c)^r + b.multiplier 1 r*((1/c)^r / (1-b.inputs.real (Icc 0 c)*b.multiplier b.q r))) /
        (1-b.inputs.real (Icc 0 c)*b.multiplier b.q (-r)) := by
  have i := (Power.int b.sum_nn one_pos r hm).comp_fst b.inputs
  have j := ((Power.int b.sum_nn b.hq (-r) hm).indicator (s := Icc 0 c) measurableSet_Icc).comp_snd b.inputs
  obtain ⟨m,e⟩ := b.via_pair (-r) hm
  have h := integral_mono_ae m (((integrable_const ((b.q/c)^r)).add i).add j)
    (b.nn.mono fun _ h => lower b.hq hr h1 hm hc h.1 h.2)
  rw [e,pair,integral_add' ((integrable_const _).add i) j,integral_add' (integrable_const _) i,
    integral_const,probReal_univ,one_smul,integral_fun_fst,integral_fun_snd,probReal_univ,one_smul,one_smul] at h
  have a := b.deleted b.hq (show -r ≤ 1 by linarith) (neg_ne_zero.mpr hr.ne') hm
    (measurableSet_Icc (a := (0:ℝ)) (b := c)) (fun _ _ i w j => ⟨i,w.trans j.2⟩)
  have v := (b.all_inputs one_pos h1 hr.ne' hm).trans
    (mul_le_mul_of_nonneg_left (b.top_bound hc hr h1 l hm) b.multi_nn)
  rw [le_div_iff₀ (sub_pos.mpr u)]
  linarith only [h,a,v]

theorem powers :
    ∃ r ∈ Ioc (0:ℝ) 1, Integrable (fun x => x^r) b.a.law ∧
      Integrable (fun x => x^(-r)) b.a.law := by
  obtain ⟨c,hc,r,hr,l,u⟩ := b.threshold
  exact ⟨r,hr,untruncate b.law.nonneg (fun _ => b.top_bound hc hr.1 hr.2 l),
    untruncate b.law.nonneg (fun _ => b.bottom_bound hc hr.1 hr.2 l u)⟩

end Base
end SparseLaw.Slope.LogInsert
