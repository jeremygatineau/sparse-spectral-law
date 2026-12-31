module

public import SparseLaw.Slope.CornerRatio

@[expose] public section


/-! # Condition both sums of the stationary two-price coupling -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner
open PoissonLaw Stationary Shared
local notation "E" => ENNReal.ofReal
abbrev Vec := Marks Bool

variable {d : ℝ≥0} {D : ℝ} (T : Bool → Trial d D)

def normalizeAt : Vec →L[ℝ] Vec :=
  ContinuousLinearMap.pi fun i => ((T i).μ)⁻¹ • ContinuousLinearMap.proj i

lemma at_apply (z : Vec) (i : Bool) : normalizeAt T z i = z i/(T i).μ := by
  simp [normalizeAt,div_eq_inv_mul]

def updateAt (z : Vec × Vec) : Vec := fun i => (T i).F (z.1 i,z.2 i)
lemma mat : Measurable (updateAt T) :=
  measurable_pi_iff.mpr fun i => (T i).mf.comp (by fun_prop)

lemma update_scale : updateAt T ∘ Prod.map (normalizeAt T) (normalizeAt T) =
    normalizeAt T ∘ Shared.update (prices fun i => (T i).q) := by
  funext z i
  simp only [Function.comp_apply,Prod.map,updateAt,Shared.update,prices,at_apply,Trial.F,
    Trial.δ,PoissonLaw.update,message]
  have p := (T i).pos
  rw [show (T i).μ^2*(z.1 i/(T i).μ)*(z.2 i/(T i).μ) = z.1 i*z.2 i by field_simp]
  ring

lemma scale_sums (A B : ProbabilityMeasure Vec)
    (e : (A : Measure Vec).map (normalizeAt T) = B) :
    (sums d d (A : Measure Vec)).map (normalizeAt T) = sums d d (B : Measure Vec) := by
  apply Measure.ext_of_charFunDual
  funext L
  have m := (normalizeAt T).continuous.measurable
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable m]
  change charFun ((sums d d (A : Measure Vec)).map (L.comp (normalizeAt T))) 1 = _
  have j : Shared.project (A : Measure Vec) (L.comp (normalizeAt T)) = Shared.project (B : Measure Vec) L := by
    apply same_law
    change _ = (B : Measure Vec).map L
    rw [← e,Measure.map_map L.continuous.measurable m]
    rfl
  rw [projected,projected,j]

structure Coupled where
  A : ProbabilityMeasure Vec
  V : ProbabilityMeasure Vec
  x : ∀ i, (A : Measure Vec).map (observe i) = (T i).X.law
  v : ∀ i, (V : Measure Vec).map (observe i) = (T i).V.law
  fixed : ((sums d d (A : Measure Vec)).prod (sums d d (A : Measure Vec))).map (updateAt T) = A
  split : sums d d (A : Measure Vec) = E (1-s d) • Measure.dirac 0 + E (s d) • (V : Measure Vec)

lemma live_input (A : ProbabilityMeasure Vec)
    (x : ∀ i, (A : Measure Vec).map (observe i) = (T i).X.law)
    (R : Measure Vec) (e : sums d d (A : Measure Vec) = E (1-s d) • Measure.dirac 0 + R) :
    ∃ V : ProbabilityMeasure Vec, R = E (s d) • (V : Measure Vec) ∧
      ∀ i, (V : Measure Vec).map (observe i) = (T i).V.law := by
  have p := Trial.sp (T true).hd
  have l (i : Bool) : R.map (observe i) = E (s d) • (T i).V.law := by
    let L : StrongDual ℝ Vec := ContinuousLinearMap.proj i
    have h : (sums d d (A : Measure Vec)).map (observe i) = (T i).U.law := by
      have j : Shared.project (A : Measure Vec) L = (T i).X := same_law (x i)
      exact (projected (A : Measure Vec) d d L).trans (by rw [j]; rfl)
    rw [e,Measure.map_add _ _ (observe_cont i).measurable,
      Measure.map_smul _ (observe_cont i).measurable.aemeasurable,
      Measure.map_dirac' (observe_cont i).measurable,(T i).up.law] at h
    exact cancel_zero h
  have m : R univ = E (s d) := by
    have a := congrArg (fun ν : Measure ℝ => ν univ) (l true)
    simpa only [Measure.map_apply (observe_cont true).measurable MeasurableSet.univ,
      preimage_univ,smul_apply,smul_eq_mul,measure_univ,mul_one] using a
  let V : ProbabilityMeasure Vec := ⟨(E (s d))⁻¹ • R,⟨by
    rw [smul_apply,smul_eq_mul,m,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr p).ne'
      ENNReal.ofReal_ne_top]⟩⟩
  have a : R = E (s d) • (V : Measure Vec) := by
    change R = _ • ((E (s d))⁻¹ • R)
    rw [smul_smul,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr p).ne'
      ENNReal.ofReal_ne_top,one_smul]
  refine ⟨V,a,fun i => cancel_scale p ?_⟩
  rw [← Measure.map_smul _ (observe_cont i).measurable.aemeasurable,← a,l]

end SparseLaw.Slope.Survival.Corner
