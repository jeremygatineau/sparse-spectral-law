module

public import SparseLaw.Slope.PoissonSecondChange

@[expose] public section


/-! # Removing the cutoff after centering at mark one -/
open MeasureTheory Set Real Filter Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Weak

structure Oscillation (d : ℝ≥0) (H : Sums → ℝ) (g : ℝ → ℝ) : Prop where
  dp : 0 < (d:ℝ)
  meas : Measurable (H ∘ positivePart)
  int : ∀ P : LogProb, Integrable g P.law
  bound : ∀ z : Sums, 0 ≤ z.1 → 0 ≤ z.2 → ∀ i t,
    |H (addMark d i z t)-H (addMark d i z 0)| ≤ g t

namespace Oscillation
variable {d : ℝ≥0} {H : Sums → ℝ} {g : ℝ → ℝ}
  (h : Oscillation d H g) {z : Sums} (u : 0 ≤ z.1) (v : 0 ≤ z.2)
  (U V : LogProb)

def fee (g : ℝ → ℝ) (U V : LogProb) := 2*((∫ t, g t ∂V.law)+(∫ t, g t ∂U.law))

def trunc (H : Sums → ℝ) (n : ℕ) := clip n ∘ H ∘ positivePart

include h
lemma meas_cut (n : ℕ) : Measurable (trunc H n) :=
  (show Continuous (clip n) by unfold clip; fun_prop).measurable.comp h.meas

include u v
lemma at_mark (i : Bool) : Measurable (fun t => H (addMark d i z t)) := by
  have j := addMark_nn h.dp u v i
  simpa only [Function.comp_def,pos_eq (j _).1 (j _).2] using
    h.meas.comp (addMark_meas d i z)

lemma mark (i : Bool) : Integrable (fun t => H (addMark d i z t)) U.law := by
  refine ((h.int U).add (integrable_const |H (addMark d i z 0)|)).mono'
    (h.at_mark u v i).aestronglyMeasurable (.of_forall fun t => ?_)
  exact (abs_sub_abs_le_abs_sub _ _).trans (h.bound z u v i t) |>.trans_eq rfl |>
    fun a => sub_le_iff_le_add.mp a

lemma centred (i : Bool) :
    |(U.pair V).applyDiff (fun t => H (addMark d i z t))| ≤
      (∫ t, g t ∂V.law)+(∫ t, g t ∂U.law) := by
  have a (P : LogProb) :
      |(∫ t, H (addMark d i z t) ∂P.law)-H (addMark d i z 0)| ≤ ∫ t, g t ∂P.law := by
    have j := norm_integral_le_of_norm_le
      (f := fun t => H (addMark d i z t)-H (addMark d i z 0)) (h.int P)
      (.of_forall (h.bound z u v i))
    rw [integral_sub (h.mark u v P i) (integrable_const _),integral_const,probReal_univ,one_smul] at j
    exact j
  exact (abs_sub_le _ (H (addMark d i z 0)) _).trans (add_le_add (a V)
    ((abs_sub_comm _ _).trans_le (a U)))

lemma step_le : |step d H (U.pair V) z| ≤ fee g U V :=
  (abs_add_le _ _).trans ((add_le_add (h.centred u v U V true) (h.centred u v U V false)).trans_eq
    (two_mul _).symm)

omit u v in
lemma step_measurable : Measurable (step d H (U.pair V) ∘ positivePart) := by
  have e : step d H (U.pair V) ∘ positivePart =
      step d (H ∘ positivePart) (U.pair V) ∘ positivePart := by
    funext x
    have j := addMark_nn h.dp (z := positivePart x) (le_max_left _ _) (le_max_left _ _)
    simp only [step,Function.comp_apply,pos_eq (j _ _).1 (j _ _).2]
  rw [e]
  exact (step_meas d _ h.meas).comp pos_meas

omit u v in
lemma cut_bound (n : ℕ) : Oscillation d (trunc H n) g := by
  refine ⟨h.dp,(h.meas_cut n).comp pos_meas,h.int,fun y a b i t => ?_⟩
  have l := addMark_nn h.dp a b i
  simp only [trunc,Function.comp_apply,pos_eq (l _).1 (l _).2]
  exact (clip_lip _ _ _).trans (h.bound y a b i t)

lemma step_limit :
    Tendsto (fun n => step d (trunc H n) (U.pair V) z) atTop (𝓝 (step d H (U.pair V) z)) := by
  have a (P : LogProb) (i : Bool) :
      Tendsto (fun n => ∫ t, trunc H n (addMark d i z t) ∂P.law) atTop
        (𝓝 (∫ t, H (addMark d i z t) ∂P.law)) := by
    have j := addMark_nn h.dp u v i
    simp only [trunc,Function.comp_apply,pos_eq (j _).1 (j _).2]
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      ((show Continuous (clip n) by unfold clip; fun_prop).measurable.comp
        (h.at_mark u v i)).aestronglyMeasurable) (h.mark u v P i).norm
        (fun n => .of_forall fun t => ?_) (.of_forall fun _ => clip_limit _)
    simpa [clip,Real.norm_eq_abs] using clip_lip n (H (addMark d i z t)) 0
  exact ((a V true).sub (a U true)).add ((a V false).sub (a U false))

end Oscillation
end SparseLaw.Slope.LogInsert.Inward
