module

public import SparseLaw.Slope.MovingLaws
public import SparseLaw.Slightly.MovingLaws

@[expose] public section


/-! # Conditional messages approaching a positive point of the critical face

For each fixed test, choose a width smaller than the cube of the
degree increment at which the scaled mean is already close to its
zero-width limit. The one-message transform theorem applies along
the resulting diagonal. Dividing by the survival probability recovers
the conditional limit, with no information about slopes needed.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival
open Stationary Stationary.Tree PoissonLaw Slightly

structure Critical (x : ℝ) where
  d : ℕ → ℝ≥0
  p : ℕ → Price
  hd : ∀ n, 1 < (d n:ℝ)
  degree : Tendsto (fun n => (d n:ℝ)) atTop (𝓝 1)
  pos : 0 < x
  price : Tendsto (fun n => (1-(p n:ℝ))/((d n:ℝ)-1)) atTop (𝓝 x)

namespace Critical

def compact (z : RealLaw) := z.law.map ENNReal.ofReal
instance compact_prob (z : RealLaw) : IsProbabilityMeasure (compact z) :=
  (Measure.isProbabilityMeasure_map_iff ENNReal.measurable_ofReal.aemeasurable).mpr z.prob

def st (z : RealLaw) (t : ℝ) := ∫ y, RR t y ∂compact z

lemma scaled_vertical {d : ℝ≥0} (hd : 1 < (d:ℝ)) (p : Price) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k : ℕ => ((d:ℝ)-1)⁻¹ * treeSti d (1/((k:ℝ)+1)) t p)
      atTop (𝓝 (((d:ℝ)-1)⁻¹ * ((1-chi d)*st (liveLaw hd p) t))) := by
  let F : ℝ≥0∞ →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨_,RR_cont ht⟩
  let f : ℝ →ᵇ ℝ := LogInsert.C1.bounded (fun y => F (ENNReal.ofReal y))
    (F.continuous.comp ENNReal.continuous_ofReal) ‖F‖ fun _ => F.norm_coe_le_norm _
  have L := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (((spec hd p).2).comp (approach p)) f
  have e : (∫ y, f y ∂(pm (law hd p) : Measure ℝ)) = (1-chi d)*st (liveLaw hd p) t := by
    have h := LogInsert.Segment.split_test (live_spec hd p)
      f.continuous.measurable (K := ‖f‖) fun _ => f.norm_coe_le_norm _
    have e : f 0 = 0 := by
      change RR t (ENNReal.ofReal 0) = 0
      rw [RR,lift_real _ _ le_rfl,Rt,zero_div]
    rw [e,mul_zero,zero_add] at h
    rw [st,compact,integral_map ENNReal.measurable_ofReal.aemeasurable
      (RR_cont ht).aestronglyMeasurable]
    exact h
  rw [e] at L
  refine (L.const_mul ((d:ℝ)-1)⁻¹).congr fun n => ?_
  let v := 1/((n:ℝ)+1)
  have w : 0 < v := by unfold v; positivity
  have a := zero_lt_one.trans hd
  have b := p.2.1
  change _ * (∫ x, f x ∂(fieldLaw a ((p:ℝ),v) : Measure ℝ)) = _
  rw [field_eq a (show ((p:ℝ),v) ∈ quadrant from ⟨b,w⟩),physical,
    integral_map (stationary_spec a b w).1.aemeasurable f.continuous.aestronglyMeasurable]
  apply congrArg (((d:ℝ)-1)⁻¹ * ·)
  unfold treeSti sti
  apply integral_congr_ae
  filter_upwards [(inputs_law a b w).nonneg,stationary_eq a b w] with z h j
  rw [j]
  exact lift_real (Rt t) 1 h

variable {x : ℝ} (P : Critical x)

def ε (n : ℕ) := (P.d n:ℝ)-1
def s (n : ℕ) := 1-chi (P.d n)
def z (n : ℕ) := liveLaw (P.hd n) (P.p n)
def b (n : ℕ) := base (P.hd n) (P.p n)

lemma eps (n : ℕ) : 0 < P.ε n := sub_pos.mpr (P.hd n)
lemma eps_limit : Tendsto P.ε atTop (𝓝 0) := by simpa [ε] using! P.degree.sub_const 1
lemma split (n : ℕ) : Split (P.s n) (P.b n).a (P.z n) := live_spec _ _
lemma spos (n : ℕ) : 0 < P.s n := (P.split n).pos
lemma ratio : Tendsto (fun n => P.s n/P.ε n) atTop (𝓝 2) := by
  let S := fun d : ℝ => 1-chi d.toNNReal
  have T : Tendsto (fun n => (P.d n:ℝ)) atTop (𝓝[>] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨P.degree,.of_forall P.hd⟩
  have A : ∀ᶠ d in 𝓝[>] (1:ℝ), 0 < S d ∧ S d = 1 - exp (-(d*S d)) := by
    filter_upwards [self_mem_nhdsWithin] with d (h : 1 < d)
    have e := Real.coe_toNNReal d (zero_lt_one.trans h).le
    have j := chi_spec (d := d.toNNReal) (by rwa [e])
    refine ⟨sub_pos.mpr j.1.2,?_⟩
    have w := j.2.1
    rw [e,show d*(chi d.toNNReal-1) = -(d*(1-chi d.toNNReal)) by ring] at w
    exact congrArg (1-·) w
  simpa only [Function.comp_def,S,s,ε,Real.toNNReal_coe] using (survival_ratio A).comp T

lemma s_limit : Tendsto P.s atTop (𝓝 0) := by
  have L := P.ratio.mul P.eps_limit
  rw [mul_zero] at L
  exact L.congr fun n => div_mul_cancel₀ _ (P.eps n).ne'

lemma q_limit : Tendsto (fun n => (P.p n:ℝ)) atTop (𝓝 1) := by
  have L := (P.price.mul P.eps_limit).const_sub 1
  rw [mul_zero,sub_zero] at L
  exact L.congr fun n => by unfold ε; rw [div_mul_cancel₀ _ (sub_pos.mpr (P.hd n)).ne',sub_sub_cancel]

end Critical
end SparseLaw.Slope.Survival
