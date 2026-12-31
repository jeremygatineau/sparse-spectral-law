module

public import SparseLaw.Slope.CubicLogMoment

@[expose] public section


/-! # Symmetric bilinear form for the critical update

Average the two orders of the reciprocal inputs. The sum branch
occurs once and each order of the reciprocal branch occurs once.
-/
open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Cubic
open Slightly
variable (a : ℝ) (k : Test) {μ ν : Measure ℝ≥0∞}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def output (ν : Measure ℝ≥0∞) := (expo.prod (mix ν)).map (fun z => grow a z.1*z.2)

lemma full_moment (t : Tame ν) :
    Integrable (fun z : ℝ × ℝ≥0∞ => lg (grow a z.1*z.2)) (expo.prod (mix ν)) :=
  (((mean_length.1.comp_fst (mix ν)).abs.const_mul |a/3|).add
    ((mix_int t).comp_snd expo).abs).mono' (lg_meas.comp step_meas).aestronglyMeasurable
      (.of_forall fun _ => length_bound _ _ _)

lemma output_moment (t : Tame ν) : Integrable lg (output a ν) :=
  (integrable_map_measure lg_meas.aestronglyMeasurable step_meas.aemeasurable).mpr
    (full_moment a t)

def sym (z : Two) := 1/3 * (grown a k (z.1+z.2) +
    grown a k (har z.1 z.2) + grown a k (har z.2 z.1))

def bi (μ ν : Measure ℝ≥0∞) := ∫ z, sym a k z ∂μ.prod ν

lemma exchange (μ ν : Measure ℝ≥0∞) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    bi a k μ ν = bi a k ν μ := by
  unfold bi
  rw [← integral_prod_swap]
  apply integral_congr_ae
  exact .of_forall fun z => by simp only [sym,Prod.fst_swap,Prod.snd_swap,add_comm z.2 z.1]; ring

lemma sym_int (t : Tame μ) (u : Tame ν) : Integrable (sym a k) (μ.prod ν) := by
  obtain ⟨h,i⟩ := branches t u
  exact (((grown_int a k add_meas h).add (grown_int a k har_meas i)).add
    (grown_int a k har_meas (branches u t).2).swap).const_mul _

theorem diagonal (t : Tame ν) :
    bi a k ν ν = ∫ X, anti k (lg X) ∂output a ν := by
  have i := grown_int a k add_meas (branches t t).1
  have j := grown_int a k har_meas (branches t t).2
  have h : Integrable (fun z => anti k (lg (grow a z.1*z.2))) (expo.prod (mix ν)) :=
    ((full_moment a t).abs.const_mul ‖k‖).mono'
      ((anti_cont k).measurable.comp (lg_meas.comp step_meas)).aestronglyMeasurable
      (.of_forall fun _ => Segment.anti_le k _)
  have e : (∫ X, anti k (lg X) ∂output a ν) = ∫ X, grown a k X ∂mix ν := by
    apply (integral_map (μ := expo.prod (mix ν)) (f := fun X => anti k (lg X))
      (step_meas (c := a)).aemeasurable
      ((anti_cont k).measurable.comp lg_meas).aestronglyMeasurable).trans
    exact integral_prod_symm _ h
  rw [e,mix_integral (grown_meas a k) i j]
  let f := fun z : Two => grown a k (har z.1 z.2)
  change (∫ z, 1/3 * ((grown a k (z.1+z.2) + f z) + f z.swap) ∂ν.prod ν) = _
  have s : Integrable (fun z => grown a k (z.1+z.2) + f z) (ν.prod ν) := i.add j
  have v : Integrable (fun z => f z.swap) (ν.prod ν) := j.swap
  have t' : Integrable f (ν.prod ν) := j
  rw [integral_const_mul,integral_add s v,integral_add i t',integral_prod_swap f]
  dsimp only [f]
  ring

end SparseLaw.Slope.LogInsert.Cubic
