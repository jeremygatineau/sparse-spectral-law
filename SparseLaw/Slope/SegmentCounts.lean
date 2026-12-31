module

public import SparseLaw.Slope.SkippedSegment

@[expose] public section


/-! # The retained one-mark law under a segment average

The two lists are independent only conditionally on the segment point.
The one-mark part is affine in that point. Its average is therefore read
at the mean segment point. The error bound is unchanged.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
open PoissonLaw Survival Skipped ResidualCounts
local notation "E" => ENNReal.ofReal

def barycentre (ρ : Measure UnitSeg) [IsProbabilityMeasure ρ] : UnitSeg :=
  ⟨∫ u, (u:ℝ) ∂ρ,integral_nonneg (fun u => u.2.1),by
    refine (le_abs_self _).trans ((norm_integral_le_of_norm_le_const (μ := ρ) (f := fun u : UnitSeg => (u:ℝ)) (C := (1:ℝ)) ?_).trans_eq
      (by simp))
    exact .of_forall fun u => by rw [Real.norm_of_nonneg u.2.1]; exact u.2.2⟩

lemma affine_mean (ρ : Measure UnitSeg) [IsProbabilityMeasure ρ] (x y : ℝ) :
    Integrable (fun u : UnitSeg => (1-u)*x+u*y) ρ ∧
    (∫ u, (1-u)*x+u*y ∂ρ) = (1-(barycentre ρ:ℝ))*x+(barycentre ρ:ℝ)*y := by
  have m : Integrable (fun u : UnitSeg => (u:ℝ)) ρ :=
    .of_bound measurable_subtype_coe.aestronglyMeasurable 1
      (.of_forall fun u => by rw [Real.norm_of_nonneg u.2.1]; exact u.2.2)
  have l : Integrable (fun u : UnitSeg => 1-(u:ℝ)) ρ := (integrable_const _).sub m
  refine ⟨(l.mul_const _).add (m.mul_const _),?_⟩
  rw [integral_add (l.mul_const _) (m.mul_const _),integral_mul_const,integral_mul_const,
    integral_sub (integrable_const _) m,integral_const,probReal_univ,one_smul]
  rfl

namespace Lists
variable (L : Lists) {z : RealLaw} (p : ∀ᵐ x ∂z.law, 0 < x)
  (ρ : Measure UnitSeg) [IsProbabilityMeasure ρ]

lemma affine {K : ℝ} {f : Residual → ℝ} (m : Measurable f)
    (b : ∀ z, 0 ≤ z.1.1 → 0 ≤ z.1.2 → |f z| ≤ K) (u : UnitSeg) :
    twoCases (L.atPoint p u).single L.gain f =
      (1-u)*twoCases L.single L.gain f + u*twoCases (mark L.d z) L.gain f := by
  have h : (L.atPoint p u).single.law =
      E (1-u) • L.single.law + E u • (mark L.d z).law := by
    change (E (1-u) • L.z.law + E u • z.law).map (fun y : ℝ => y/L.d) = _
    have g : Measurable (fun y : ℝ => y/L.d) := by fun_prop
    rw [Measure.map_add _ _ g,Measure.map_smul _ g.aemeasurable,Measure.map_smul _ g.aemeasurable]
    rfl
  let G (i : Bool) (x : ℝ × ℝ) := f (triple i x)
  have integral {v : RealLaw} (a : ∀ᵐ x ∂v.law, 0 < x) (i : Bool) :
      Integrable (G i) (v.law.prod L.gain.law) := by
    refine .of_bound (m.comp (triple_meas i)).aestronglyMeasurable K ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae a] with x h
    cases i
    · exact b (triple false x) le_rfl h.le
    · exact b (triple true x) h.le le_rfl
  have e (i : Bool) :
      (∫ x, G i x ∂(L.atPoint p u).single.law.prod L.gain.law) =
      (1-u)*(∫ x, G i x ∂L.single.law.prod L.gain.law) +
        u*(∫ x, G i x ∂(mark L.d z).law.prod L.gain.law) := by
    have : IsFiniteMeasure (E (1-u) • L.single.law) := Measure.smul_finite _ ENNReal.ofReal_ne_top
    have : IsFiniteMeasure (E u • (mark L.d z).law) := Measure.smul_finite _ ENNReal.ofReal_ne_top
    rw [h,Measure.add_prod,Measure.prod_smul_left,Measure.prod_smul_left,
      integral_add_measure ((integral L.single_pos i).smul_measure ENNReal.ofReal_ne_top)
        ((integral (mark_pos L.dp p) i).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal (sub_nonneg.mpr u.2.2),
      ENNReal.toReal_ofReal u.2.1,smul_eq_mul,smul_eq_mul]
  unfold twoCases
  simp only [G] at e
  rw [e true,e false]
  ring

theorem average_approx :
    (L.average p ρ).Approx (L.atPoint p (barycentre ρ)).single L.gain L.error := by
  refine ⟨(L.atPoint p _).single_pos.mono fun _ h => h.le,
    L.gain_pos.mono fun _ h => h.le,?_⟩
  intro K k f m b
  have i : Integrable f (L.average p ρ).μ :=
    .of_bound m.aestronglyMeasurable K ((L.average p ρ).valid.mono fun _ h => b _ h.1 h.2.1)
  have j : Integrable (fun u => ∫ z, f z ∂(L.atPoint p u).data.μ) ρ := by
    change Integrable f ((L.kernel p ∘ₖ Kernel.const Unit ρ) ()) at i
    exact i.integral_comp
  obtain ⟨a,h⟩ := affine_mean ρ (twoCases L.single L.gain f) (twoCases (mark L.d z) L.gain f)
  rw [L.integrate p ρ i,L.affine p m b,← h,← integral_sub j a,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := K*L.error) ?_).trans_eq (by simp)
  refine .of_forall fun u => ?_
  simp only [Real.norm_eq_abs,← L.affine p m b]
  exact (L.atPoint p u).approx.error k f m b

end Lists
end SparseLaw.Slope.LogInsert
