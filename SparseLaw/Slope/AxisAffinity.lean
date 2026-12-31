module

public import SparseLaw.Slope.AxisCritical

@[expose] public section


/-! # Affinity of the cubic residual law along probability segments -/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Cubic
open Slightly PoissonLaw
local notation "E" => ENNReal.ofReal
variable (μ ν : Measure ℝ≥0∞) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def chord (u : UnitSeg) := E (1-u) • μ + E u • ν
instance (u : UnitSeg) : IsProbabilityMeasure (chord μ ν u) := by
  constructor
  simp only [chord,add_apply,smul_apply,smul_eq_mul,measure_univ,mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr u.2.2) u.2.1,sub_add_cancel,ENNReal.ofReal_one]

lemma mark_chord (u : UnitSeg) : mark (chord μ ν u) = blend (mark μ) (mark ν) u := by
  have e : (chord μ ν u).map ENNReal.toReal = (blend (mark μ) (mark ν) u).law := by
    rw [chord,Measure.map_add _ _ ENNReal.measurable_toReal,
      Measure.map_smul _ ENNReal.measurable_toReal.aemeasurable,
      Measure.map_smul _ ENNReal.measurable_toReal.aemeasurable]
    rfl
  generalize h : blend (mark μ) (mark ν) u = b at e ⊢
  cases b
  unfold mark
  congr 1

lemma residual_chord (a : ℝ) (u : UnitSeg) :
    (data a (chord μ ν u)).μ = E (1-u) • (data a μ).μ + E u • (data a ν).μ := by
  have : IsFiniteMeasure (E (1-u) • μ) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (E u • ν) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  change E (2/3) • pair a (chord μ ν u) =
    E (1-u) • (E (2/3) • pair a μ) + E u • (E (2/3) • pair a ν)
  rw [smul_comm (E (1-u)),smul_comm (E u),← smul_add]
  unfold pair chord
  rw [Measure.add_prod,Measure.prod_smul_left,Measure.prod_smul_left,
    Measure.map_add _ _ (ml a),Measure.map_add _ _ (mr a),
    Measure.map_smul _ (ml a).aemeasurable,Measure.map_smul _ (ml a).aemeasurable,
    Measure.map_smul _ (mr a).aemeasurable,Measure.map_smul _ (mr a).aemeasurable,
    smul_add (E (1-u)),smul_add (E u),add_add_add_comm]

theorem average_chord (a : ℝ) (ρ : Measure UnitSeg) [IsProbabilityMeasure ρ]
    {f : Residual → ℝ} (i : Integrable f (data a μ).μ) (j : Integrable f (data a ν).μ) :
    (∫ u, ∫ z, f z ∂(data a (chord μ ν u)).μ ∂ρ) =
      ∫ z, f z ∂(data a (chord μ ν (barycentre ρ))).μ := by
  have e (u : UnitSeg) : (∫ z, f z ∂(data a (chord μ ν u)).μ) =
      (1-u)*(∫ z, f z ∂(data a μ).μ)+u*(∫ z, f z ∂(data a ν).μ) := by
    rw [residual_chord,integral_add_measure (i.smul_measure ENNReal.ofReal_ne_top)
      (j.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr u.2.2),ENNReal.toReal_ofReal u.2.1,
      smul_eq_mul,smul_eq_mul]
  simp_rw [e]
  exact (affine_mean ρ _ _).2

end SparseLaw.Slope.LogInsert.Cubic
