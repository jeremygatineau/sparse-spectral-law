module

public import SparseLaw.Slope.PositiveLaw
public import SparseLaw.Slightly.Palm
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Fractional moments before removing the field

Keep the divisor of the distinguished child in the Poisson estimate.
This gives the coefficient dχ(dq)⁻ʳ at a zero-width limit.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Stationary Stationary.Tree

def moment (a : RealLaw) (r : ℝ) := ∫ x, x^r ∂a.law
def factor (d p r : ℝ) := (1/p)^r * d^(1-r)

variable {d : ℝ≥0} {p c η r : ℝ}

lemma factor_eq (hd : 0 < (d:ℝ)) (hp : 0 < p) (r : ℝ) :
    factor d p r = d*(d*p)^(-r) := by
  rw [factor,Real.rpow_neg (by positivity),Real.mul_rpow hd.le hp.le,Real.div_rpow zero_le_one hp.le,
    Real.one_rpow,Real.rpow_sub hd,Real.rpow_one]
  ring

lemma width_integrable (hd : 0 < (d:ℝ)) (hp : 0 < p) (he : 0 < η) (hr : 0 < r)
    {a : RealLaw} (F : Fixed d p η a.law) :
    Integrable (fun x => x^r) a.law := by
  have e := F.unique hd hp he (field_fixed hd (x := (p,η)) ⟨hp,he⟩)
  rw [e]
  refine .of_bound (by fun_prop) ((1/η)^r) ?_
  filter_upwards [field_range hd (x := (p,η)) ⟨hp,he⟩] with x h
  rw [Real.norm_of_nonneg (Real.rpow_nonneg h.1 r)]
  exact Real.rpow_le_rpow h.1 h.2 hr.le

lemma width_input (hd : 0 < (d:ℝ)) (hp : 0 < p) (he : 0 < η) (hr : r ∈ Ioc (0:ℝ) 1)
    {a : RealLaw} (F : Fixed d p η a.law) :
    Integrable (fun x => x^r) (mixture d η a).law ∧
      moment (mixture d η a) r ≤ η^r + (d:ℝ)^(1-r)*moment a r := by
  let u := Stationary.Tree.inputs d p η
  have h : Law (poisson d) d p η u := inputs_law hd hp he
  have X : (poisson d).map (u.X p) = a.law := h.fixed.unique hd hp he F
  have V : (poisson d).map u.V = (mixture d η a).law := by
    have eq : (⟨(poisson d).map (u.X p),h.fixed.prob⟩ : RealLaw) = a := by cases a; simp_all only
    rw [← eq]
    exact h.mix.map_eq h.measurable h.iid h.children inferInstance
  have m := (h.children 0).aemeasurable_snd
  have i : Integrable (fun x => x^r) ((poisson d).map (u.X p)) := by
    rw [X]
    exact width_integrable hd hp he hr.1 F
  obtain ⟨v,w⟩ := Slightly.rpow_input_sharp h hd he hr.1 hr.2 ((integrable_map_measure i.1 m).mp i)
  have j := h.copies.aemeasurable_snd
  have k : Integrable (fun x => x^r) ((poisson d).map u.V) :=
    (integrable_map_measure (by fun_prop) j).mpr v
  unfold moment
  rw [← V,← X,integral_map j k.1,integral_map m i.1]
  exact ⟨k,w⟩

lemma width_step (hd : 0 < (d:ℝ)) (hp : 0 < p) (he : 0 < η) (hr : r ∈ Ioc (0:ℝ) 1)
    (hc : 0 < c) {a : RealLaw} (F : Fixed d p η a.law) :
    moment a r ≤ (1/c)^r + (1/p)^r*η^r +
      (mixture d η a).law.real (Icc 0 c)*factor d p r*moment a r := by
  let u := mixture d η a
  have U := input_nn d he.le F.nonneg
  have i := width_integrable hd hp he hr.1 F
  obtain ⟨j,k⟩ := width_input hd hp he hr F
  have e : (u.law.prod u.law).map (message p) = a.law := F.equation
  have v : Integrable (fun x => x^r) ((u.law.prod u.law).map (message p)) := by rwa [e]
  have m := (measurable_message p).aemeasurable (μ := u.law.prod u.law)
  have J := (integrable_map_measure v.1 m).mp v
  let S := Icc 0 c
  have L := ((integrable_const (μ := u.law) (1:ℝ)).indicator (s := S) measurableSet_Icc).mul_prod
    (j.const_mul ((1/p)^r))
  have step : ∀ᵐ z ∂u.law.prod u.law, message p z ^ r ≤
      (1/c)^r + S.indicator (fun _ => (1:ℝ)) z.1 * ((1/p)^r * z.2^r) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae U,Measure.quasiMeasurePreserving_snd.ae U]
      with z l w
    have pq := add_pos_of_pos_of_nonneg hp (mul_nonneg l w)
    have n : 0 ≤ message p z := div_nonneg w pq.le
    by_cases h : z.1 ≤ c
    · rw [indicator_of_mem (show z.1 ∈ S from ⟨l,h⟩),one_mul,← Real.mul_rpow (by positivity) w,
        one_div p,inv_mul_eq_div]
      exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow n
        (div_le_div_of_nonneg_left w hp (le_add_of_nonneg_right (mul_nonneg l w))) hr.1.le)
    rw [indicator_of_notMem (show z.1 ∉ S from fun j => h j.2),zero_mul,add_zero]
    refine Real.rpow_le_rpow n ?_ hr.1.le
    rw [message,div_le_div_iff₀ pq hc]
    nlinarith
  have h := integral_mono_ae J ((integrable_const ((1/c)^r)).add L) step
  simp only [Function.comp_apply] at h
  rw [← integral_map m v.1,e,integral_add' (integrable_const _) L,integral_const,
    probReal_univ,one_smul,integral_prod_mul (S.indicator (fun _ => (1:ℝ))) (fun v : ℝ => (1/p)^r*v^r),integral_const_mul,
    integral_indicator_const _ (show MeasurableSet S from measurableSet_Icc),smul_eq_mul,mul_one] at h
  have g : u.law.real S * ((1/p)^r * η^r) ≤ (1/p)^r * η^r :=
    mul_le_of_le_one_left (by positivity) ((measureReal_mono (subset_univ S)).trans_eq probReal_univ)
  have f := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k
    (show 0 ≤ (1/p)^r by positivity)) (measureReal_nonneg (μ := u.law) (s := S))
  unfold factor moment at *
  unfold S u at *
  linarith only [g,h,f]

end SparseLaw.Slope.Survival
