module

public import SparseLaw.Slope.Segments
public import SparseLaw.Slope.SkippedError
public import Mathlib.Probability.Kernel.Composition.Prod

@[expose] public section


/-! # Sample the segment point before sampling either list -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
open PoissonLaw Survival

lemma blend_pos {a c : RealLaw} (p : ∀ᵐ x ∂a.law, 0 < x)
    (t : ∀ᵐ x ∂c.law, 0 < x) (u : UnitSeg) : ∀ᵐ x ∂(blend a c u).law, 0 < x :=
  ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure p _,Measure.ae_smul_measure t _⟩

namespace Lists
variable (L : Lists) {z : RealLaw} (p : ∀ᵐ x ∂z.law, 0 < x)
  (ρ : Measure UnitSeg) [IsProbabilityMeasure ρ]

def atPoint (u : UnitSeg) : Lists :=
  { L with z := blend L.z z u, live := blend_pos L.live p u }

def inputsK : Kernel UnitSeg ℝ :=
  ⟨fun u => (L.atPoint p u).inputs,measurable_compound (L.d*L.s.toNNReal) L.d L.z z⟩

instance : IsMarkovKernel (L.inputsK p) := ⟨fun u => show IsProbabilityMeasure (L.atPoint p u).inputs from inferInstance⟩

def short : Kernel UnitSeg Residual :=
  (((L.inputsK p) ×ₖ (L.inputsK p)).restrict
    (measurableSet_singleton ((0:ℝ),(0:ℝ))).compl) ×ₖ Kernel.const UnitSeg L.gain.law

lemma short_eq (u : UnitSeg) :
    L.short p u = (L.atPoint p u).both.prod L.gain.law := by
  rw [short,Kernel.prod_apply,Kernel.const_apply,Kernel.restrict_apply,Kernel.prod_apply]
  rfl

def kernel : Kernel UnitSeg Residual where
  toFun u := (L.atPoint p u).data.μ
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h := (Measure.measurable_coe hs).comp (L.short p).measurable
    simp only [Function.comp_def,short_eq] at h
    exact (measurable_const (a := ENNReal.ofReal L.scale)).mul h

instance : IsFiniteKernel (L.kernel p) := by
  refine ⟨ENNReal.ofReal L.total,ENNReal.ofReal_lt_top,fun u => ?_⟩
  change (L.atPoint p u).data.μ univ ≤ ENNReal.ofReal (L.atPoint p u).total
  rw [← (L.atPoint p u).data_mass,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]

def average : Skipped where
  d := L.d
  q := L.q
  dp := L.dp
  qp := L.hq
  μ := (L.kernel p ∘ₖ Kernel.const Unit ρ) ()
  finite := inferInstance
  valid := by
    have m : MeasurableSet {y : Residual | 0 ≤ y.1.1 ∧ 0 ≤ y.1.2 ∧ 0 < y.2} := by
      simp only [ofPred_and]
      exact (measurableSet_le measurable_const measurable_fst.fst).inter
        ((measurableSet_le measurable_const measurable_fst.snd).inter
          (measurableSet_lt measurable_const measurable_snd))
    rw [Kernel.comp_apply,Kernel.const_apply,ae_iff,
      Measure.bind_apply _ (L.kernel p).measurable.aemeasurable]
    · exact lintegral_eq_zero_of_ae_eq_zero (.of_forall fun u =>
        ae_iff.mp (L.atPoint p u).data.valid)
    · exact m.compl

theorem integrate {f : Residual → ℝ} (h : Integrable f (L.average p ρ).μ) :
    (∫ z, f z ∂(L.average p ρ).μ) = ∫ u, (∫ z, f z ∂(L.atPoint p u).data.μ) ∂ρ :=
  Kernel.integral_comp (η := L.kernel p) (κ := Kernel.const Unit ρ) (a := ()) h

theorem signed_average (f : Test) (u : ℝ) :
    (L.average p ρ).branch.L f u =
      ∫ v, (L.atPoint p v).data.branch.L f u ∂ρ := by
  simp_rw [← Skipped.observe_L,Skipped.observe]
  apply L.integrate
  let Q := L.average p ρ
  refine .of_bound (Q.measured false f u).aestronglyMeasurable (2*‖f‖) ?_
  filter_upwards [Q.valid] with z h
  obtain ⟨a,b,m⟩ := Q.range u h.1 h.2.1
  change |Q.c u z*f (Q.x u z) - Q.b u z*f (Q.y u z)| ≤ _
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg a,abs_of_nonneg b,two_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans
    (f.norm_coe_le_norm _)) ((mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans
      (f.norm_coe_le_norm _))

end Lists
end SparseLaw.Slope.LogInsert
