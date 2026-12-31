module

public import SparseLaw.Slope.SkippedLists

@[expose] public section


/-! # Error from discarding the cases with two or more residual marks -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open ResidualCounts PoissonLaw Skipped
local notation "E" => ENNReal.ofReal

variable (L : Lists)
def main := (axes L.single).prod L.gain.law
instance : IsFiniteMeasure L.main := by unfold main; infer_instance
def keep := E L.w • L.main
instance : IsFiniteMeasure L.keep := Measure.smul_finite _ ENNReal.ofReal_ne_top
def rest := L.data.μ - L.keep
instance : IsFiniteMeasure L.rest := ⟨(Measure.sub_le (μ := L.data.μ) (ν := L.keep) univ).trans_lt
  (measure_lt_top _ _)⟩

lemma decompose : L.rest + L.keep = L.data.μ := Measure.sub_add_cancel_of_le L.lower

lemma main_eq :
    L.main = (L.single.law.prod L.gain.law).map (triple true) +
      (L.single.law.prod L.gain.law).map (triple false) := by
  have i {f : ℝ → ℝ × ℝ} (m : Measurable f) :
      (L.single.law.map f).prod L.gain.law =
        (L.single.law.prod L.gain.law).map (Prod.map f id) := by
    simpa only [Measure.map_id] using
      Measure.map_prod_map L.single.law L.gain.law m measurable_id
  rw [main,axes,Measure.add_prod,i (by fun_prop),i (by fun_prop)]
  rfl

lemma main_mass : L.main.real univ = 2 := by
  rw [main_eq,Measure.real,add_apply,Measure.map_apply (triple_meas _) MeasurableSet.univ,
    Measure.map_apply (triple_meas _) MeasurableSet.univ,preimage_univ,preimage_univ,measure_univ]
  norm_num

lemma rest_mass : L.rest.real univ = L.total - 2*L.w := by
  have e := congrArg (fun μ : Measure Residual => μ.real univ) L.decompose
  have j : L.keep.real univ = L.w*2 := by
    rw [keep,Measure.real,smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal L.wp,
      ← Measure.real,L.main_mass]
  rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),L.data_mass,j] at e
  linarith

def error := L.total - 2*L.w + 2*|L.w-2/3|

theorem approx : L.data.Approx L.single L.gain L.error := by
  refine ⟨L.single_pos.mono fun _ h => h.le,L.gain_pos.mono fun _ h => h.le,?_⟩
  intro K _ f mf b
  have J : ∀ᵐ z ∂L.data.μ, ‖f z‖ ≤ K :=
    L.data.valid.mono fun _ h => b _ h.1 h.2.1
  rw [← L.decompose,ae_add_measure_iff] at J
  have r : Integrable f L.rest := .of_bound mf.aestronglyMeasurable K J.1
  have v : ∀ᵐ z ∂L.main, ‖f z‖ ≤ K := by
    rw [main_eq,ae_add_measure_iff,ae_map_iff (triple_meas _).aemeasurable
      (measurableSet_le mf.norm measurable_const),ae_map_iff (triple_meas _).aemeasurable
      (measurableSet_le mf.norm measurable_const)]
    have g : ∀ᵐ z ∂L.single.law.prod L.gain.law, 0 < z.1 :=
      Measure.quasiMeasurePreserving_fst.ae L.single_pos
    exact ⟨g.mono fun z h => b (triple true z) h.le le_rfl,
      g.mono fun z h => b (triple false z) le_rfl h.le⟩
  have i : Integrable f L.main := .of_bound mf.aestronglyMeasurable K v
  have j : Integrable f L.keep := .of_bound mf.aestronglyMeasurable K J.2
  have t : twoCases L.single L.gain f = 2/3 * ∫ z, f z ∂L.main := by
    rw [main_eq] at i ⊢
    rw [integral_add_measure i.left_of_add_measure i.right_of_add_measure,
      integral_map (triple_meas _).aemeasurable mf.aestronglyMeasurable,
      integral_map (triple_meas _).aemeasurable mf.aestronglyMeasurable]
    rfl
  have h := norm_integral_le_of_norm_le_const J.1
  have k := norm_integral_le_of_norm_le_const v
  rw [L.rest_mass,Real.norm_eq_abs] at h
  rw [L.main_mass,Real.norm_eq_abs] at k
  rw [← L.decompose,integral_add_measure r j,t,keep,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal L.wp,add_sub_assoc,← sub_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add h (mul_le_mul_of_nonneg_left k (abs_nonneg _))).trans_eq (by unfold error; ring)

end SparseLaw.Slope.LogInsert.Lists
