module

public import SparseLaw.Slope.ConditionalJetAmplitude
public import SparseLaw.Slope.CornerRatio

@[expose] public section


/-! # Reading the radial mass from the same residual count pair

The empty numerator and the deleted single child contribute zero to
the observable. The only change of measure is the joint mass s(1-r).
-/
open MeasureTheory ProbabilityTheory Set Finset Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner.Trial
open Stationary Stationary.Tree PoissonLaw Slightly Slightly.ConditionalJet Parameters
variable {d : ℝ≥0} {D : ℝ} (T : Trial d D)

def flux (t A B : ℝ) := t*A*B/(1+t*A*B)
def observe (Y : Ω → ℝ) (t : ℝ) (w : Ω) :=
  flux t (sumAt true Y w) (sumAt false Y w)
def listFlux (t : ℝ) (k : ℕ × ℕ) (z : Lists) :=
  flux t (∑ i ∈ range k.1, z.1 i) (∑ i ∈ range k.2, z.2 i)

def atPair (z : ℝ × ℝ) := T.δ*(z.2*T.F z.swap)
lemma atPair_meas : Measurable T.atPair :=
  (measurable_snd.mul (T.mf.comp measurable_swap)).const_mul _

lemma atPair_integral :
    Integrable T.atPair (T.U.law.prod T.U.law) ∧
    (∫ z, T.atPair z ∂T.U.law.prod T.U.law) = 1 - LogInsert.Segment.meanRead d (law T.hd T.q) T.q := by
  let f := fun z : ℝ × ℝ => z.1*T.F z
  have b : (∫ z, f z ∂T.U.law.prod T.U.law) = s d*(s d*T.theta) := by
    rw [switch T.up.pos T.up.le T.up.law (fun _ => by simp [F,PoissonLaw.update])
      (by simp) T.theta_int]
    simp [theta]
  have j : Integrable f (T.U.law.prod T.U.law) := by
    refine ((T.u_int.mul_prod T.u_int).const_mul (2:ℝ)).mono'
      (measurable_fst.mul T.mf).aestronglyMeasurable ?_
    filter_upwards [T.positive_pair] with z h
    unfold f
    rw [Real.norm_of_nonneg (mul_nonneg h.1 (T.f_bound h).1)]
    exact (mul_le_mul_of_nonneg_left (T.f_bound h).2 h.1).trans_eq (by simp; ring)
  have e : T.atPair = (fun z => T.δ*f z) ∘ Prod.swap := rfl
  rw [e]
  refine ⟨Measure.measurePreserving_swap.integrable_comp_of_integrable (j.const_mul _),?_⟩
  simp only [Function.comp_apply]
  rw [integral_const_mul,← integral_map measurable_swap.aemeasurable
    (show Measurable f from measurable_fst.mul T.mf).aestronglyMeasurable,Measure.prod_swap,b,T.mass]

lemma listFlux_eq (k : ℕ × ℕ) (z : Lists) :
    T.atPair (Prod.map (inputSum d 0 k.1) (inputSum d 0 k.2) z) = listFlux T.tilt k z := by
  let A := ∑ i ∈ range k.1, z.1 i
  let B := ∑ i ∈ range k.2, z.2 i
  have p := T.dp
  have q := T.qp
  have e : 1 + T.tilt*A*B = (T.q + T.δ*(B/d)*(A/d))/(T.q:ℝ) := by
    unfold tilt
    field_simp
  simp only [atPair,F,PoissonLaw.update,Prod.map,Prod.swap,inputSum,PoissonMoments.input,zero_add]
  change T.δ*(B/d*(A/d/(T.q+T.δ*(B/d)*(A/d)))) = T.tilt*A*B/(1+T.tilt*A*B)
  rw [e,div_div_eq_mul_div,← mul_div_assoc,← mul_div_assoc]
  unfold tilt
  field_simp

def value (k : ℕ × ℕ) := ∫ z, listFlux T.tilt k z ∂T.lists

lemma unconditioned :
    HasSum (fun k : ℕ × ℕ => (poissonWeight T.params.intensity k.1 *
      poissonWeight T.params.intensity k.2) * T.value k)
      (1 - LogInsert.Segment.meanRead d (law T.hd T.q) T.q) := by
  have e : T.U.law = Measure.sum (block T.params.intensity d 0 T.Z) := by
    rw [T.intensity]
    exact T.xp.thin d 0
  let : ∀ i, IsFiniteMeasure (block T.params.intensity d 0 T.Z i) := fun i => by
    constructor
    rw [block,smul_apply,smul_eq_mul,Measure.map_apply (measurable_inputSum _ _ _)
      MeasurableSet.univ,Set.preimage_univ,measure_univ,mul_one]
    exact measure_lt_top _ _
  obtain ⟨u,h⟩ := T.atPair_integral
  rw [← h,e,Measure.prod_sum]
  rw [e,Measure.prod_sum] at u
  refine (hasSum_integral_measure u).congr_fun ?_
  intro k
  rw [block,block,Measure.prod_smul_left,Measure.prod_smul_right,integral_smul_measure,
    integral_smul_measure,poissonMeasure_singleton_eq,poissonMeasure_singleton_eq,
    ENNReal.toReal_ofReal poissonWeight_nonneg,ENNReal.toReal_ofReal poissonWeight_nonneg,
    smul_eq_mul,smul_eq_mul,mul_assoc,Measure.map_prod_map _ _ (measurable_inputSum _ _ _)
      (measurable_inputSum _ _ _),integral_map
        ((measurable_inputSum _ _ _).prodMap (measurable_inputSum _ _ _)).aemeasurable
        T.atPair_meas.aestronglyMeasurable]
  simp_rw [T.listFlux_eq]
  rfl

lemma accepted :
    HasSum (fun k : ℕ × ℕ => T.params.mass * (T.params.count k * T.value k))
      (1 - LogInsert.Segment.meanRead d (law T.hd T.q) T.q) := by
  refine T.unconditioned.congr_fun ?_
  rintro ⟨k,j⟩
  unfold Parameters.count
  split
  next e =>
    simp only [Prod.mk.injEq] at e
    rcases e with rfl|⟨rfl,rfl⟩ <;> simp [value,listFlux,flux]
  rw [← mul_assoc,mul_div_cancel₀ _ T.params.mp.ne']

end SparseLaw.Slope.Survival.Corner.Trial
