module

public import SparseLaw.Slope.CornerPowers

@[expose] public section


/-! # Integrals over the original lists

Separate the switch for the opposite list before squaring any
estimate. In the mean constraint and the radial observable both
lists have to be positive.
-/
open MeasureTheory Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner
open PoissonLaw Stationary
local notation "E" => ENNReal.ofReal

section
variable {Ω : Type} [MeasurableSpace Ω] [Zero Ω] [MeasurableSingletonClass Ω]
  {a v : Measure Ω} [IsProbabilityMeasure v] {s : ℝ}
  (p : 0 < s) (l : s ≤ 1) (e : a = E (1-s) • Measure.dirac 0 + E s • v)

include p l e in
lemma switch {F : Ω × Ω → ℝ} (z : ∀ y, F (y,0) = 0)
    (i : Integrable (fun x => F (0,x)) v) (j : Integrable F (v.prod v)) :
    (∫ x, F x ∂a.prod a) =
      (1-s)*(s*∫ x, F (0,x) ∂v) + s*(s*∫ x, F x ∂v.prod v) := by
  have d : IsFiniteMeasure (E (1-s) • Measure.dirac (0:Ω)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have b : IsFiniteMeasure (E s • v) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  let w := Measure.dirac (0:Ω)
  have i0 : Integrable F (w.prod w) := by
    rw [show w = Measure.dirac 0 from rfl,Measure.dirac_prod,Measure.map_dirac' (by fun_prop)]
    exact integrable_dirac (by simp)
  have iv : Integrable F (w.prod v) := by
    rw [show w = Measure.dirac 0 from rfl,Measure.dirac_prod]
    exact (measurableEmbedding_prodMk_left _).integrable_map_iff.mpr i
  have vi : Integrable F (v.prod w) := by
    rw [show w = Measure.dirac 0 from rfl,Measure.prod_dirac]
    refine (measurableEmbedding_prod_mk_right _).integrable_map_iff.mpr ?_
    simp [Function.comp_def,z]
  have ii {μ : Measure Ω} [IsProbabilityMeasure μ] (h : Integrable F (μ.prod w)) (k : Integrable F (μ.prod v)) :
      Integrable F (μ.prod a) := by
    rw [e,Measure.prod_add,Measure.prod_smul_right,Measure.prod_smul_right]
    exact (h.smul_measure ENNReal.ofReal_ne_top).add_measure (k.smul_measure ENNReal.ofReal_ne_top)
  have t {μ : Measure Ω} [IsProbabilityMeasure μ] (h : Integrable F (μ.prod w))
      (k : Integrable F (μ.prod v)) :
      (∫ x, F x ∂μ.prod a) = s * ∫ x, F x ∂μ.prod v := by
    rw [e,Measure.prod_add,Measure.prod_smul_right,Measure.prod_smul_right,
      integral_add_measure (h.smul_measure ENNReal.ofReal_ne_top) (k.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal p.le,
      Measure.prod_dirac,(measurableEmbedding_prod_mk_right _).integral_map]
    simp [z,smul_eq_mul]
  have ma : IsProbabilityMeasure a := by
    constructor
    rw [e,add_apply,smul_apply,smul_apply,measure_univ,measure_univ,smul_eq_mul,smul_eq_mul,
      mul_one,mul_one,← ENNReal.ofReal_add (sub_nonneg.mpr l) p.le,sub_add_cancel,ENNReal.ofReal_one]
  have u : a.prod a = E (1-s) • w.prod a + E s • v.prod a := by
    conv => lhs; arg 1; rw [e]
    rw [Measure.add_prod,Measure.prod_smul_left,Measure.prod_smul_left]
  rw [u,integral_add_measure ((ii i0 iv).smul_measure ENNReal.ofReal_ne_top)
    ((ii vi j).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal p.le,ENNReal.toReal_ofReal (sub_nonneg.mpr l),smul_eq_mul,smul_eq_mul,
    t i0 iv,t vi j]
  simp [w,Measure.dirac_prod,(measurableEmbedding_prodMk_left (0:Ω)).integral_map]

end

namespace Trial
variable {d : ℝ≥0} {D : ℝ} (T : Trial d D)

def F (z : ℝ × ℝ) := update T.q T.δ z
def theta := ∫ z, z.1*T.F z ∂T.V.law.prod T.V.law
def lambda := ∫ z, (z.1*z.2)*T.F z ∂T.V.law.prod T.V.law

lemma mf : Measurable T.F := measurable_update _ _
lemma vnn : ∀ᵐ x ∂T.V.law, 0 ≤ x := T.up.active.mono fun _ h => h.le
lemma vpn : ∀ᵐ z ∂T.V.law.prod T.V.law, 0 ≤ z.1 ∧ 0 ≤ z.2 :=
  (Measure.quasiMeasurePreserving_fst.ae T.vnn).and (Measure.quasiMeasurePreserving_snd.ae T.vnn)
lemma mean_v : (∫ x, x ∂T.V.law) = 1 := (one _).symm.trans T.input_unit
lemma v_int : Integrable id T.V.law := by simpa using! T.vm 1
lemma f_bound {z : ℝ × ℝ} (h : 0 ≤ z.1 ∧ 0 ≤ z.2) :
    0 ≤ T.F z ∧ T.F z ≤ 2*z.2 := by
  have p := T.qp
  have m := sq_nonneg T.μ
  obtain ⟨i,j⟩ := h
  unfold F update δ
  refine ⟨by positivity,(div_le_div_of_nonneg_left j (by norm_num : (0:ℝ)<1/2)
    (T.half.trans (le_add_of_nonneg_right (by positivity)))).trans_eq ?_⟩
  ring

lemma theta_int : Integrable (fun z => z.1*T.F z) (T.V.law.prod T.V.law) := by
  have h := T.mf
  refine ((T.v_int.mul_prod T.v_int).const_mul (2:ℝ)).mono' (by fun_prop) ?_
  filter_upwards [T.vpn] with z p
  rw [Real.norm_of_nonneg (mul_nonneg p.1 (T.f_bound p).1)]
  exact (mul_le_mul_of_nonneg_left (T.f_bound p).2 p.1).trans_eq (by simp; ring)

lemma lambda_int : Integrable (fun z => z.1*z.2*T.F z) (T.V.law.prod T.V.law) := by
  have h := T.mf
  refine ((T.v_int.mul_prod (T.vm 2)).const_mul (2:ℝ)).mono' (by fun_prop) ?_
  filter_upwards [T.vpn] with z p
  have i := mul_nonneg p.1 p.2
  rw [Real.norm_of_nonneg (mul_nonneg i (T.f_bound p).1)]
  exact (mul_le_mul_of_nonneg_left (T.f_bound p).2 i).trans_eq (by simp; ring)

end Trial
end SparseLaw.Slope.Survival.Corner
