module

public import SparseLaw.Slope.SkippedAction
public import SparseLaw.Slope.CubicHarmonic

@[expose] public section


/-! # The two critical residual pairs, including the independent length -/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Cubic
open Slightly

abbrev Sample := ℝ≥0∞ × ℝ
def left (a : ℝ) (z : Sample) : Residual := ((z.1.toReal,0),exp (a/3*z.2))
def right (a : ℝ) (z : Sample) : Residual := ((0,z.1.toReal),exp (a/3*z.2))
lemma ml (a : ℝ) : Measurable (left a) := by unfold left; fun_prop
lemma mr (a : ℝ) : Measurable (right a) := by unfold right; fun_prop

def pair (a : ℝ) (ν : Measure ℝ≥0∞) :=
  (ν.prod expo).map (left a) + (ν.prod expo).map (right a)

def data (a : ℝ) (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] : Skipped where
  d := 1
  q := 1
  dp := one_pos
  qp := one_pos
  μ := ENNReal.ofReal (2/3) • pair a ν
  finite := by unfold pair; exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  valid := by
    refine Measure.ae_smul_measure ?_ _
    have e : MeasurableSet {z : Residual | 0 ≤ z.1.1 ∧ 0 ≤ z.1.2 ∧ 0 < z.2} := by
      simp only [ofPred_and]
      exact (measurableSet_le measurable_const measurable_fst.fst).inter
        ((measurableSet_le measurable_const measurable_fst.snd).inter
          (measurableSet_lt measurable_const measurable_snd))
    rw [pair,ae_add_measure_iff,ae_map_iff (ml a).aemeasurable e,ae_map_iff (mr a).aemeasurable e]
    exact ⟨.of_forall fun z => ⟨ENNReal.toReal_nonneg,le_rfl,exp_pos _⟩,
      .of_forall fun z => ⟨le_rfl,ENNReal.toReal_nonneg,exp_pos _⟩⟩

variable {a : ℝ} {ν : Measure ℝ≥0∞} [IsProbabilityMeasure ν]

theorem opposite (F : Fixed a ν) : Nonempty (data a ν).branch.Opposite := by
  apply Skipped.opposite_branch
  have h : (ν.prod expo).map (right a) {z | 0 < z.1.2} ≠ 0 := by
    rw [Measure.map_apply (mr a) (measurableSet_lt measurable_const measurable_fst.snd)]
    have m : ∀ᵐ z ∂ν.prod expo, 0 < (right a z).1.2 :=
      (Measure.quasiMeasurePreserving_fst.ae F.tame.ne).mono fun z h => ENNReal.toReal_pos h.1 h.2
    exact (lt_of_lt_of_le (by simp : (0:ℝ≥0∞) < ν.prod expo univ)
      (measure_mono_ae (m.mono fun z hz _ => hz))).ne'
  simp [data,pair,h]

def reading (a : ℝ) (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] (n : ℕ) (f : Test) (u : ℝ)
    (z : Sample) :=
  (data a ν).eval n f u (left a z) + (data a ν).eval n f u (right a z)

lemma mr_reading (n : ℕ) (f : Test) (u : ℝ) : Measurable (reading a ν n f u) :=
  (((data a ν).meval _ _ _).comp (ml a)).add (((data a ν).meval _ _ _).comp (mr a))

lemma read_bound (n : ℕ) (f : Test) (u : ℝ) (z : Sample) :
    ‖reading a ν n f u z‖ ≤ 4*‖f‖ := by
  refine (norm_add_le _ _).trans ?_
  have x := (data a ν).eval_bound n f u (z := left a z) ENNReal.toReal_nonneg le_rfl
  have y := (data a ν).eval_bound n f u (z := right a z) le_rfl ENNReal.toReal_nonneg
  linarith only [x,y]

lemma ri (n : ℕ) (f : Test) (u : ℝ) : Integrable (reading a ν n f u) (ν.prod expo) :=
  .of_bound (mr_reading n f u).aestronglyMeasurable _ (.of_forall (read_bound _ _ _))

theorem action (n : ℕ) (f : Test) (u : ℝ) :
    (data a ν).action n f u = 2/3 * ∫ z, reading a ν n f u z ∂ν.prod expo := by
  let g := (data a ν).eval n f u
  have m : Measurable g := (data a ν).meval n f u
  have h : Integrable g (ENNReal.ofReal (2/3) • pair a ν) := (data a ν).ieval n f u
  have i := (integrable_smul_measure (by norm_num) ENNReal.ofReal_ne_top).mp h
  obtain ⟨l,r⟩ := integrable_add_measure.mp i
  have x := (integrable_map_measure m.aestronglyMeasurable (ml a).aemeasurable).mp l
  have y := (integrable_map_measure m.aestronglyMeasurable (mr a).aemeasurable).mp r
  change (∫ z, g z ∂(ENNReal.ofReal (2/3) • pair a ν)) =
    2/3 * ∫ z, g (left a z) + g (right a z) ∂ν.prod expo
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by norm_num),pair,
    integral_add_measure l r,integral_map (ml a).aemeasurable m.aestronglyMeasurable,
    integral_map (mr a).aemeasurable m.aestronglyMeasurable]
  exact congrArg (fun v : ℝ => 2/3*v) (integral_add x y).symm

end SparseLaw.Slope.LogInsert.Cubic
