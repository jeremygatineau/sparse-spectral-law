module

public import SparseLaw.MessageLaw.ReferencePair
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section
namespace SparseLaw.MessageLaw
open Stationary.Tree

namespace Reference

variable {d : ℝ≥0} {q v M A B ε : ℝ}

lemma tree_pair (hd : 0 < (d:ℝ)) (hq : 0 < q) (hv : 0 < v) (hv' : v ≤ 1)
    (mx : (∫ w, (inputs d q v).X q w ∂poisson d) ≤ M)
    {R : FiniteLaw} (four : R.E (fun s => s^4) ≤ B) (hb : 0 < B) (bm : M+1 ≤ B)
    (ha : 0 < A) (he : 0 ≤ ε)
    (close : Close R ((poisson d).map (inputs d q v).V) ε)
    {F : ℝ → ℝ → ℝ} (t : Test F A) :
    |R.E (fun s => R.E (F s)) -
      ∫ w, F ((inputs d q v).V w) ((inputs d q v).U w) ∂poisson d| ≤
        (A*(2+B) + A*(1+B))*ε := by
  let p := inputs d q v
  let μ := (poisson d).map p.V
  have law := inputs_law hd hq hv
  have mv : Measurable p.V := measurable_branchInput d v (stationary_spec hd hq hv).1 true
  have mu := law.copies.aemeasurable_fst
  have mp := mu.prodMk mv.aemeasurable
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff mv.aemeasurable).2 inferInstance
  have eq : (poisson d).map (fun w => (p.U w, p.V w)) = μ.prod μ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map mu mv.aemeasurable).mp law.independent,
      law.copies.map_eq]
  have nn : ∀ᵐ x ∂μ, 0 ≤ x := (ae_map_iff mv.aemeasurable measurableSet_Ici).mpr
    ((law.positive hv).mono fun _ h => h.2.le)
  have m := law.moments hd hq hv
  have ii : Integrable (fun x => x) μ :=
    (integrable_map_measure measurable_id.aestronglyMeasurable mv.aemeasurable).mpr m.one.int
  have im : (∫ x, x ∂μ) ≤ B := by
    unfold μ p
    rw [integral_map (f := fun x => x) mv.aemeasurable (by fun_prop)]
    change (∫ w, (inputs d q v).V w ∂poisson d) ≤ B
    rw [m.one.eq]
    exact (add_le_add mx hv').trans bm
  have i : Integrable (fun z : ℝ × ℝ => F z.2 z.1) (μ.prod μ) := by
    rw [← eq, integrable_map_measure t.meas.aestronglyMeasurable mp]
    refine (((integrable_const (1:ℝ)).add m.two.int).const_mul A).mono'
      (t.meas.aestronglyMeasurable.comp_aemeasurable mp) ?_
    filter_upwards [law.positive hv] with w hw
    rw [Real.norm_eq_abs]
    exact t.size _ _ hw.2.le hw.1.le
  have b := pair close he nn ii im four hb ha t i
  change |R.E _ - ∫ z, F z.2 z.1 ∂μ.prod μ| ≤ _ at b
  rw [← eq, integral_map mp t.meas.aestronglyMeasurable] at b
  exact b

lemma rounding (hd : 0 < (d:ℝ)) (hq : 0 < q) (hv : 0 < v)
    (mx : (∫ w, (inputs d q v).X q w ∂poisson d) ≤ M)
    {n : ℕ} {P : FiniteLaw} {r : ℝ → ℝ} (mr : Measurable r) (nr : ∀ x, 0 ≤ r x)
    (er : ∀ᵐ w ∂poisson d, r (stationary d q v w) ≤ stationary d q v w ∧
      stationary d q v w ≤ r (stationary d q v w) + 1/n)
    (e : ∀ g : ℝ → ℝ, (∫ w, g (r (stationary d q v w)) ∂poisson d) = P.E g)
    {J : Jet} (h : J.Bound 1) :
    |(∫ w, center J ((inputs d q v).X q w) ∂poisson d) - P.E (center J)| ≤
      (1+2*M)/n := by
  let X := (inputs d q v).X q
  have law := inputs_law hd hq hv
  have ix : Integrable X (poisson d) := by simpa [X] using law.power hq hv 1
  have eq := stationary_eq hd hq hv
  have b : ∀ᵐ w ∂poisson d, r (X w) ≤ X w ∧ X w ≤ r (X w) + 1/n := by
    filter_upwards [eq, er] with w ew hw
    rwa [ew] at hw
  have ic : ∀ f : Env → ℝ, AEMeasurable f (poisson d) →
      (∀ᵐ w ∂poisson d, 0 ≤ f w ∧ f w ≤ X w) →
      Integrable (fun w => center J (f w)) (poisson d) := by
    intro f mf hf
    refine .of_bound ((center_meas J).comp_aemeasurable mf).aestronglyMeasurable
      ((1+1/v)*(1/v)) ?_
    filter_upwards [hf, law.bounded hq hv] with w hw bw
    rw [Real.norm_eq_abs]
    exact (center_size h hw.1).trans (mul_le_mul (add_le_add_right (hw.2.trans bw) _)
      (hw.2.trans bw) hw.1 (by positivity))
  have i1 := ic X ix.aemeasurable (law.nonneg.mono fun _ hn => ⟨hn, le_rfl⟩)
  have i2 := ic (fun w => r (X w)) (mr.comp_aemeasurable ix.aemeasurable)
    (b.mono fun _ hw => ⟨nr _, hw.1⟩)
  have ep : P.E (center J) = ∫ w, center J (r (X w)) ∂poisson d :=
    (e _).symm.trans (integral_congr_ae (eq.mono fun _ ew => congrArg (fun x => center J (r x)) ew))
  rw [ep, ← integral_sub i1 i2]
  refine abs_integral_le_integral_abs.trans ?_
  have iu := (integrable_const (1:ℝ)).add (ix.const_mul 2)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (iu.div_const (n:ℝ)) ?_).trans ?_
  · filter_upwards [b, law.nonneg] with w hw hn
    refine (center_lip h hn (nr (X w))).trans ?_
    change (1+X w+r (X w))*|X w-r (X w)| ≤ (1+2*X w)/n
    rw [abs_of_nonneg (sub_nonneg.mpr hw.1), div_eq_mul_one_div]
    exact mul_le_mul (by linarith [hw.1]) (by linarith [hw.2])
      (sub_nonneg.mpr hw.1) (by unfold X at *; positivity)
  · change (∫ w, (1+2*X w)/n ∂poisson d) ≤ _
    rw [integral_div, integral_add (integrable_const _) (ix.const_mul 2),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    gcongr

end Reference
end SparseLaw.MessageLaw
