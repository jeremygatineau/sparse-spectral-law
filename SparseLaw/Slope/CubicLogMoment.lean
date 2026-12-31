module

public import SparseLaw.Slope.SkippedAdjoint

@[expose] public section


/-! # Log moments of the critical update for two arbitrary inputs -/
open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Cubic
open Slightly

abbrev Live (X : ℝ≥0∞) := X ≠ 0 ∧ X ≠ ∞

lemma log_sum {X Y : ℝ≥0∞} (x : Live X) (y : Live Y) :
    |lg (X+Y)| ≤ |lg X| + |lg Y| + |log 2| := by
  have v {Z : ℝ≥0∞} (z : Live Z) : Rel |lg Z| Z.toReal 1 := by
    have m := Rel.exp_pair (show |lg Z-0| ≤ |lg Z| by simp)
    rwa [lg,exp_log (ENNReal.toReal_pos z.1 z.2),exp_zero] at m
  have h := (((v x).mono (le_add_of_nonneg_right (abs_nonneg (lg Y)))).add
    ((v y).mono (le_add_of_nonneg_left (abs_nonneg (lg X))))).log_bound (by positivity)
  rw [one_add_one_eq_two,← ENNReal.toReal_add x.2 y.2] at h
  calc
    _ = |(lg (X+Y)-log 2)+log 2| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h le_rfl)

lemma log_har {X Y : ℝ≥0∞} (x : Live X) (y : Live Y) :
    |lg (har X Y)| ≤ |lg X| + |lg Y| + |log 2| := by
  have t := log_sum (X := X⁻¹) ⟨ENNReal.inv_ne_zero.mpr x.2,ENNReal.inv_ne_top.mpr x.1⟩ y
  simpa only [har,lg,ENNReal.toReal_inv,Real.log_inv,abs_neg] using t

lemma mean_length : Integrable (fun s => s) expo ∧ (∫ s, |s| ∂expo) = 1 := by
  have h := expo_pow 1
  rw [integral_congr_ae (expo_pos.mono fun s t => abs_of_pos t)]
  simpa using h

lemma length_bound (a s : ℝ) (X : ℝ≥0∞) :
    |lg (grow a s*X)| ≤ |a/3| * |s|+|lg X| := by
  by_cases j : X = 0
  · simp [j,lg]; positivity
  by_cases t : X = ∞
  · simp [t,ENNReal.mul_top grow_ne_zero,lg]; positivity
  rw [lg_grow j t,← abs_mul]
  exact abs_add_le _ _

variable {μ ν : Measure ℝ≥0∞} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (a : ℝ) (k : Test)

def grown (X : ℝ≥0∞) := ∫ s, anti k (lg (grow a s*X)) ∂expo

lemma grown_meas : Measurable (grown a k) :=
  ((anti_cont k).measurable.comp (lg_meas.comp
    ((grow_meas.comp measurable_snd).mul measurable_fst))).stronglyMeasurable.integral_prod_right'.measurable

lemma length_int (X : ℝ≥0∞) :
    Integrable (fun s => anti k (lg (grow a s*X))) expo := by
  refine (((mean_length.1.abs.const_mul |a/3|).add (integrable_const |lg X|)).const_mul
    ‖k‖).mono' ((anti_cont k).measurable.comp (lg_meas.comp
      (grow_meas.mul measurable_const))).aestronglyMeasurable (.of_forall fun s => ?_)
  exact (Segment.anti_le k _).trans
    (mul_le_mul_of_nonneg_left (length_bound _ _ _) (norm_nonneg _))

lemma grown_bound (X : ℝ≥0∞) :
    ‖grown a k X‖ ≤ ‖k‖*(|a/3|+|lg X|) := by
  have i := mean_length.1.abs.const_mul |a/3|
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (length_int a k X).norm
      ((i.add (integrable_const |lg X|)).const_mul ‖k‖) (.of_forall fun s =>
        (Segment.anti_le k _).trans (mul_le_mul_of_nonneg_left
          (length_bound a s X) (norm_nonneg _)))).trans_eq ?_)
  simp only [Pi.add_apply,integral_const_mul,integral_add i (integrable_const _),
    mean_length.2,integral_const,probReal_univ,one_smul,mul_one]

lemma grown_int {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
    {f : Ω → ℝ≥0∞} (m : Measurable f) (i : Integrable (fun z => lg (f z)) ρ) :
    Integrable (fun z => grown a k (f z)) ρ :=
  (((integrable_const |a/3|).add i.abs).const_mul ‖k‖).mono'
    ((grown_meas a k).comp m).aestronglyMeasurable (.of_forall fun _ => grown_bound a k _)

lemma branches (t : Tame μ) (u : Tame ν) :
    Integrable (fun z : Two => lg (z.1 + z.2)) (μ.prod ν) ∧
    Integrable (fun z : Two => lg (har z.1 z.2)) (μ.prod ν) := by
  have h := ((t.int.comp_fst ν).abs.add (u.int.comp_snd μ).abs).add (integrable_const |log 2|)
  have l : ∀ᵐ z ∂μ.prod ν, Live z.1 ∧ Live z.2 :=
    (Measure.quasiMeasurePreserving_fst.ae t.ne).and
    (Measure.quasiMeasurePreserving_snd.ae u.ne)
  exact ⟨h.mono' (lg_meas.comp add_meas).aestronglyMeasurable (l.mono fun _ v => log_sum v.1 v.2),
    h.mono' (lg_meas.comp har_meas).aestronglyMeasurable (l.mono fun _ v => log_har v.1 v.2)⟩

lemma mix_int (t : Tame ν) : Integrable lg (mix ν) := by
  obtain ⟨h,j⟩ := branches t t
  exact integrable_add_measure.mpr
    ⟨((integrable_map_measure lg_meas.aestronglyMeasurable add_meas.aemeasurable).mpr h).smul_measure
        ENNReal.ofReal_ne_top,
      ((integrable_map_measure lg_meas.aestronglyMeasurable har_meas.aemeasurable).mpr j).smul_measure
        ENNReal.ofReal_ne_top⟩

end SparseLaw.Slope.LogInsert.Cubic
