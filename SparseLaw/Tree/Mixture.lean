module

public import Mathlib.Probability.IdentDistrib
public import SparseLaw.Tree.PoissonLaw
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! Poisson mixtures and one branching step, at the level of laws.

`Mixture μ d η V X` says that V has the law of η + d⁻¹ Σ_{i<n} Xᵢ with an independent n ~ Poisson(d).
Integrals over V are sums over the count (`Mixture.lintegral`, `Mixture.hasSum_integral`).
For iid nonnegative children the size-bias identity `PoissonLaw.mecke` gives each moment of V from
the previous one (`mecke_pow`) and hence the first three moments in closed form (`Mixture.raw`).
Nonnegative powers are integrated by Tonelli, so integrability is a conclusion and not an
assumption. `Step` is one step of the message recursion without its update rule. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.PoissonMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {d : ℝ≥0} {η : ℝ} {V : Ω → ℝ} {X : ℕ → Ω → ℝ}

/-- V has the law of the normalized sum η + d⁻¹ Σ_{i<n} Xᵢ over an independent Poisson count n. -/
def Mixture (μ : Measure Ω) (d : ℝ≥0) (η : ℝ) (V : Ω → ℝ) (X : ℕ → Ω → ℝ) : Prop :=
  μ.map V = Measure.sum (fun n => poissonMeasure d {n} • μ.map (input X η d n))

/-- The integral of a nonnegative function of V, count by count. -/
lemma Mixture.lintegral (h : Mixture μ d η V X) (hV : AEMeasurable V μ)
    (hX : ∀ i, AEMeasurable (X i) μ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f (V ω) ∂μ) =
      ∑' n, ENNReal.ofReal (poissonWeight d n) * ∫⁻ ω, f (input X η d n ω) ∂μ := by
  rw [← lintegral_map' hf.aemeasurable hV, h, lintegral_sum_measure]
  exact tsum_congr fun n => by
    rw [lintegral_smul_measure, smul_eq_mul, poissonMeasure_singleton_eq,
      lintegral_map' hf.aemeasurable (aemeasurable_input hX η d n)]

/-- The integral of a function of V, count by count. -/
lemma Mixture.hasSum_integral (h : Mixture μ d η V X) (hV : AEMeasurable V μ)
    (hX : ∀ i, AEMeasurable (X i) μ) {f : ℝ → ℝ} (hf : Measurable f)
    (int : Integrable (fun ω => f (V ω)) μ) :
    HasSum (fun n => poissonWeight d n * ∫ ω, f (input X η d n ω) ∂μ) (∫ ω, f (V ω) ∂μ) := by
  have int := (integrable_map_measure hf.aestronglyMeasurable hV).mpr int
  rw [← integral_map hV hf.aestronglyMeasurable, h]
  rw [h] at int
  refine (hasSum_integral_measure int).congr_fun fun n => ?_
  rw [integral_smul_measure, integral_map (aemeasurable_input hX η d n) hf.aestronglyMeasurable,
    smul_eq_mul, poissonMeasure_singleton_eq, ENNReal.toReal_ofReal poissonWeight_nonneg]

open PoissonLaw
variable {Y : Ω → ℝ}

/-- For iid children the law of V depends only on the law of one child. -/
lemma Mixture.map_eq (h : Mixture μ d η V X) (hm : ∀ i, Measurable (X i))
    (ind : iIndepFun X μ) (copies : ∀ i, IdentDistrib (X i) Y μ μ)
    (pr : IsProbabilityMeasure (μ.map Y)) :
    μ.map V = (mixture d η ⟨μ.map Y, pr⟩).law := by
  have ec : μ.map (fun ω i => X i ω) = iidLaw ⟨μ.map Y, pr⟩ := by
    have := ind.isProbabilityMeasure
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hm).mp ind]
    simp only [(copies _).map_eq, iidLaw]
  rw [h, mixture]
  congr 1
  funext n
  rw [← ec, Measure.map_map (measurable_inputSum d η n) (measurable_pi_iff.mpr hm)]
  rfl

/-- The Poisson mixture of nonnegative children is at least the shift. -/
lemma mixture_ge (d : ℝ≥0) (η : ℝ) (hm : ∀ i, Measurable (X i))
    (hx : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ X i ω) :
    ∀ᵐ u ∂Measure.sum (fun n => poissonMeasure d {n} • μ.map (input X η d n)), η ≤ u := by
  refine Measure.ae_sum_iff.mpr fun n => Measure.ae_smul_measure ?_ _
  rw [ae_map_iff (aemeasurable_input (fun i => (hm i).aemeasurable) η d n) measurableSet_Ici]
  filter_upwards [ae_all_iff.mpr hx] with ω hw
  exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun j _ => hw j) d.coe_nonneg)

/-- One branching step at the level of laws. The children are iid copies of the incoming message Y.
The inputs U and V are independent copies of the Poisson mixture of η + d⁻¹ Σ children. No update
rule and no sign condition appear here. Stationary.Law and FiniteDepth.Law are built from it. -/
structure Step (μ : Measure Ω) (d : ℝ≥0) (η : ℝ) (Y U V : Ω → ℝ) (child : ℕ → Ω → ℝ) :
    Prop where
  independent : IndepFun U V μ
  copies : IdentDistrib U V μ μ
  measurable : ∀ i, Measurable (child i)
  iid : iIndepFun child μ
  children : ∀ i, IdentDistrib (child i) Y μ μ
  mix : Mixture μ d η V child

variable {U : Ω → ℝ} {child : ℕ → Ω → ℝ}

/-- Children of a nonnegative message are nonnegative. -/
lemma Step.child_nonneg (S : Step μ d η Y U V child) (hy : ∀ᵐ ω ∂μ, 0 ≤ Y ω) (i : ℕ) :
    ∀ᵐ ω ∂μ, 0 ≤ child i ω :=
  (S.children i).symm.ae_snd (p := fun t => 0 ≤ t) measurableSet_Ici hy

/-- Both inputs are at least the shift when the message is nonnegative. -/
lemma Step.ge (S : Step μ d η Y U V child) (hy : ∀ᵐ ω ∂μ, 0 ≤ Y ω) :
    ∀ᵐ ω ∂μ, η ≤ U ω ∧ η ≤ V ω := by
  have hv : ∀ᵐ ω ∂μ, η ≤ V ω :=
    ae_of_ae_map S.copies.aemeasurable_snd (p := fun z => η ≤ z)
      (S.mix ▸ mixture_ge d η S.measurable (S.child_nonneg hy))
  exact (S.copies.symm.ae_snd (p := fun z => η ≤ z) measurableSet_Ici hv).and hv

variable [IsProbabilityMeasure μ]
local notation "E" => ENNReal.ofReal

/-- The expectation of a constant. -/
lemma mean_const (r : ℝ) : Mean μ (fun _ => r) r :=
  ⟨integrable_const _, by simp⟩

/-- One moment from the previous one: E (V - η) V^k = E P(V), where P(u) = E Y (u + Y/d)^k is a
polynomial of degree k. The finite right side also gives integrability at order k + 1. -/
lemma Mixture.mecke_pow (h : Mixture μ d η V X) (hm : ∀ i, Measurable (X i))
    (ind : iIndepFun X μ) (copies : ∀ i, IdentDistrib (X i) Y μ μ)
    (hy : ∀ᵐ ω ∂μ, 0 ≤ Y ω) (he : 0 ≤ η) (hd : 0 < (d:ℝ))
    (hv : AEMeasurable V μ) (hn : ∀ᵐ ω ∂μ, η ≤ V ω)
    (k : ℕ) {r s : ℝ} {P : ℝ → ℝ} (prev : Mean μ (fun ω => V ω ^ k) r)
    (inner : ∀ u, Mean μ (fun ω => Y ω * (u + Y ω / d)^k) (P u))
    (outer : Mean μ (fun ω => P (V ω)) s) :
    Mean μ (fun ω => V ω ^ (k+1)) (η*r+s) := by
  have my := (copies 0).aemeasurable_snd
  let a : RealLaw := ⟨μ.map Y, inferInstance⟩
  have ha : ∀ᵐ y ∂a.law, 0 ≤ y := (ae_map_iff my measurableSet_Ici).mpr hy
  have eq := PoissonLaw.mecke d η a hd ha (F := fun u => E (u^k)) (by fun_prop)
  have map : μ.map V = (mixture d η a).law := h.map_eq hm ind copies _
  have mg : Measurable (fun z : ℝ × ℝ => E z.2 * E ((z.1 + z.2 / d)^k)) := by fun_prop
  rw [← map, lintegral_map' (by fun_prop) hv,
    lintegral_map' mg.lintegral_prod_right'.aemeasurable hv] at eq
  have pos (u : ℝ) (hu : η ≤ u) : 0 ≤ᵐ[μ] (fun ω => Y ω * (u + Y ω / d)^k) :=
    hy.mono fun ω hw => mul_nonneg hw (pow_nonneg (add_nonneg (he.trans hu)
      (div_nonneg hw hd.le)) _)
  have hp : 0 ≤ᵐ[μ] (fun ω => P (V ω)) := hn.mono fun ω hw =>
    (integral_nonneg_of_ae (pos _ hw)).trans_eq (inner _).eq
  let f := fun ω => (V ω - η) * V ω ^ k
  have hf : 0 ≤ᵐ[μ] f := hn.mono fun ω hw =>
    mul_nonneg (sub_nonneg.mpr hw) (pow_nonneg (he.trans hw) _)
  have e : (∫⁻ ω, E (f ω) ∂μ) = E s := by
    rw [← outer.eq, ofReal_integral_eq_lintegral_ofReal outer.int hp]
    refine Eq.trans ?_ (eq.trans ?_)
    · apply lintegral_congr_ae
      filter_upwards [hn] with ω hw
      exact ENNReal.ofReal_mul (sub_nonneg.mpr hw)
    apply lintegral_congr_ae
    filter_upwards [hn] with ω hw
    change (∫⁻ y, E y * E ((V ω + y / d)^k) ∂μ.map Y) = E (P (V ω))
    rw [lintegral_map' (by fun_prop) my, ← (inner _).eq,
      ofReal_integral_eq_lintegral_ofReal (inner _).int (pos _ hw)]
    apply lintegral_congr_ae
    filter_upwards [hy] with i hi
    exact (ENNReal.ofReal_mul hi).symm
  have mf : AEMeasurable f μ := (hv.sub_const _).mul (hv.pow_const _)
  have I : Mean μ f s := by
    constructor
    · exact ⟨mf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hf).mpr
        (by rw [e]; exact ENNReal.ofReal_lt_top)⟩
    rw [integral_eq_lintegral_of_nonneg_ae hf mf.aestronglyMeasurable, e,
      ENNReal.toReal_ofReal ((integral_nonneg_of_ae hp).trans_eq outer.eq)]
  convert (prev.scale η).add I using 1
  funext ω
  unfold f
  ring

/-- The first three moments of a Poisson mixture of iid nonnegative children. -/
theorem Mixture.raw (h : Mixture μ d η V X)
    (hm : ∀ i, Measurable (X i)) (ind : iIndepFun X μ)
    (copies : ∀ i, IdentDistrib (X i) Y μ μ)
    (hy : ∀ᵐ ω ∂μ, 0 ≤ Y ω) (he : 0 ≤ η) (hd : 0 < (d:ℝ))
    (hv : AEMeasurable V μ) (hn : ∀ᵐ ω ∂μ, η ≤ V ω)
    {a b c : ℝ} (H : Raw μ Y a b c) :
    Raw μ V (a+η) ((a+η)^2+b/d) ((a+η)^3+3*(a+η)*b/d+c/(d:ℝ)^2) := by
  have recPow := h.mecke_pow hm ind copies hy he hd hv hn
  have one : Mean μ V (a+η) := by
    simpa only [Nat.zero_add, pow_one, mul_one, add_comm η a] using
      recPow 0 (r := 1) (P := fun _ => a) (by simpa using (mean_const (μ := μ) 1))
        (fun _ => by simpa using H.one) (mean_const a)
  have two : Mean μ (fun ω => V ω ^ 2) ((a+η)^2+b/d) := by
    have inner (u : ℝ) : Mean μ (fun i => Y i * (u + Y i / d)^1) (a*u+b/d) := by
      convert (H.one.scale u).add (H.two.scale (1/d)) using 1
      · funext i; ring
      · ring
    convert recPow 1 (by simpa using one) inner ((one.scale a).add (mean_const (b/d))) using 1
    ring
  refine ⟨one, two, ?_⟩
  have inner (u : ℝ) : Mean μ (fun i => Y i * (u + Y i / d)^2)
      (a*u^2 + (2*b/d)*u + c/(d:ℝ)^2) := by
    convert ((H.one.scale (u^2)).add (H.two.scale (2*u/d))).add
      (H.three.scale (1/(d:ℝ)^2)) using 1
    · funext i; ring
    · ring
  convert recPow 2 two inner (((two.scale a).add (one.scale (2*b/d))).add
    (mean_const (c/(d:ℝ)^2))) using 1
  ring

/-- The first three input moments from those of the incoming message. -/
lemma Step.raw (S : Step μ d η Y U V child)
    (hy : ∀ᵐ ω ∂μ, 0 ≤ Y ω) (he : 0 < η) (hd : 0 < (d : ℝ)) {a b c : ℝ} (H : Raw μ Y a b c) :
    Raw μ V (a+η) ((a+η)^2+b/d) ((a+η)^3+3*(a+η)*b/d+c/(d:ℝ)^2) :=
  S.mix.raw S.measurable S.iid S.children hy he.le hd S.copies.aemeasurable_snd
    ((S.ge hy).mono fun _ h => h.2) H

end SparseLaw.PoissonMoments
