module

public import SparseLaw.Flow.FieldBudget
public import SparseLaw.Flow.InsertReal

@[expose] public section


/-! # Deletion on two Poisson lists of paired marks

At one endpoint retain the child removed. At the other retain both
residual lists, independently of that child. There is no assumption
about existence of a joint fixed law.
-/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Joint
open Stationary.Tree PoissonMoments

abbrev Mark := ℝ × ℝ
abbrev Side := ℕ × (ℕ → Mark)
abbrev Star := Side × Side
abbrev Cut := Star × Mark

variable {d : ℝ≥0} {μ : Measure Mark} [IsProbabilityMeasure μ]

abbrev side (d : ℝ≥0) (μ : Measure Mark) [IsProbabilityMeasure μ] :=
  (poissonMeasure d).prod (envMeasure μ)
abbrev root (d : ℝ≥0) (μ : Measure Mark) [IsProbabilityMeasure μ] :=
  (side d μ).prod (side d μ)

def cut (w : Star) (i : ℕ) : Cut := (((w.1.1-1,w.1.2 ∘ Flow.skip i),w.2),w.1.2 i)

@[fun_prop] lemma mcut (i : ℕ) : Measurable (fun w => cut w i) := by
  simp only [cut,Function.comp_def]
  fun_prop

def incident {R : Type} [AddCommMonoid R] (f : Cut → R) (w : Star) :=
  ∑ i ∈ Finset.range w.1.1, f (cut w i)

lemma measurable_incident {R : Type} [AddCommMonoid R] [MeasurableSpace R] [MeasurableAdd₂ R]
    {f : Cut → R} (mf : Measurable f) : Measurable (incident f) := by
  have h : Measurable (fun p : ℕ × Star => ∑ i ∈ Finset.range p.1, f (cut p.2 i)) :=
    measurable_from_prod_countable_right fun n =>
      Finset.measurable_fun_sum (f := fun i w => f (cut w i)) (Finset.range n)
        fun i _ => mf.comp (mcut i)
  exact h.comp ((measurable_fst.comp measurable_fst).prodMk measurable_id)

lemma split (μ : Measure Mark) [IsProbabilityMeasure μ] (i : ℕ) : MeasurePreserving
    (fun z : ℕ → Mark => (z ∘ Flow.skip i,z i)) (envMeasure μ) ((envMeasure μ).prod μ) := by
  have h : Function.Injective (Flow.skip i) := by
    intro j k e
    unfold Flow.skip at e
    split_ifs at e <;> omega
  have ind : IndepFun (readAt (Flow.skip i)) (fun z : ℕ → Mark => z i) (envMeasure μ) :=
    (indep_readAt μ (f := Flow.skip i) (g := fun _ => i)
      (by intros; unfold Flow.skip; split <;> omega)).comp measurable_id (measurable_pi_apply 0)
  refine ⟨(measurable_readAt _).prodMk (measurable_pi_apply _),?_⟩
  exact ((indepFun_iff_map_prod_eq_prod_map_map (measurable_readAt _).aemeasurable
    (measurable_pi_apply _).aemeasurable).mp ind).trans
    (congrArg₂ Measure.prod (readAt_preserving _ h).map_eq (infinitePi_eval _ i))

lemma bias (d : ℝ≥0) (n : ℕ) :
    (↑(n+1 : ℕ) : ℝ≥0∞) * poissonMeasure d {n+1} =
      ENNReal.ofReal d * poissonMeasure d {n} := by
  rw [poissonMeasure_singleton_eq,poissonMeasure_singleton_eq,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [poissonWeight,Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp

/-! The deletion acts on the first list only. The second one may have any law. -/
variable {ν : Measure Side} [IsProbabilityMeasure ν]

lemma root_integral {f : Star → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ w, f w ∂(side d μ).prod ν) =
      ∫⁻ v, ∑' n, (∫⁻ z, f ((n,z),v) ∂envMeasure μ)*poissonMeasure d {n} ∂ν := by
  rw [lintegral_prod_symm _ mf.aemeasurable]
  refine lintegral_congr fun v => ?_
  rw [lintegral_prod (fun x : Side => f (x,v)) (by fun_prop),lintegral_countable']

lemma delete_nonneg {f : Cut → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ w, incident f w ∂(side d μ).prod ν) = ENNReal.ofReal d * ∫⁻ e, f e ∂((side d μ).prod ν).prod μ := by
  let g := fun w => ∫⁻ y, f (w,y) ∂μ
  have mg : Measurable g := mf.lintegral_prod_right'
  rw [lintegral_prod _ mf.aemeasurable,root_integral (measurable_incident mf),root_integral mg,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun v => ?_
  rw [tsum_eq_zero_add' CompleteLattice.summable,← ENNReal.tsum_mul_left]
  simp only [incident,Finset.range_zero,Finset.sum_empty,lintegral_zero,zero_mul,zero_add]
  refine tsum_congr fun n => ?_
  have e (i : ℕ) : (∫⁻ z, f (cut ((n+1,z),v) i) ∂envMeasure μ) =
      ∫⁻ z, g ((n,z),v) ∂envMeasure μ := by
    let F := fun p : (ℕ → Mark) × Mark => f (((n,p.1),v),p.2)
    have mF : Measurable F := by unfold F; fun_prop
    exact ((split μ i).lintegral_comp mF).trans (lintegral_prod F mF.aemeasurable)
  rw [lintegral_finsetSum (f := fun i z => f (cut ((n+1,z),v) i)) _ (fun i _ => by fun_prop),
    Finset.sum_congr rfl (fun i _ => e i),Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_comm (↑(n+1 : ℕ) : ℝ≥0∞),mul_assoc,bias]
  ac_rfl

variable {f : Cut → ℝ}

lemma delete_pos (mf : Measurable f) (hf : ∀ e, 0 ≤ f e)
    (hi : Integrable f (((side d μ).prod ν).prod μ)) :
    Integrable (incident f) ((side d μ).prod ν) ∧
    (∫ w, incident f w ∂(side d μ).prod ν) = d * ∫ e, f e ∂((side d μ).prod ν).prod μ := by
  have m := (measurable_incident mf).aestronglyMeasurable (μ := (side d μ).prod ν)
  have n : 0 ≤ᵐ[(side d μ).prod ν] incident f := .of_forall fun _ => Finset.sum_nonneg fun _ _ => hf _
  have E : (∫⁻ w, ENNReal.ofReal (incident f w) ∂(side d μ).prod ν) =
      ENNReal.ofReal d * ∫⁻ e, ENNReal.ofReal (f e) ∂((side d μ).prod ν).prod μ := by
    rw [← delete_nonneg mf.ennreal_ofReal]
    exact lintegral_congr fun w => ENNReal.ofReal_sum_of_nonneg (fun _ _ => hf _)
  constructor
  · refine ⟨m,(hasFiniteIntegral_iff_ofReal n).mpr ?_⟩
    rw [E]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((hasFiniteIntegral_iff_ofReal (.of_forall hf)).mp hi.2)
  rw [integral_eq_lintegral_of_nonneg_ae n m,E,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal d.coe_nonneg,
    integral_eq_lintegral_of_nonneg_ae (.of_forall hf) mf.aestronglyMeasurable]

theorem delete (mf : Measurable f) (hi : Integrable f (((side d μ).prod ν).prod μ)) :
    Integrable (incident f) ((side d μ).prod ν) ∧
    (∫ w, incident f w ∂(side d μ).prod ν) = d * ∫ e, f e ∂((side d μ).prod ν).prod μ := by
  obtain ⟨ip,ep⟩ := delete_pos (mf.max measurable_const)
    (fun _ => le_max_right _ 0) hi.pos_part
  obtain ⟨im,em⟩ := delete_pos (mf.neg.max measurable_const)
    (fun _ => le_max_right _ 0) hi.neg.pos_part
  have h : incident f = fun w => incident (fun e => max (f e) 0) w -
      incident (fun e => max ((-f) e) 0) w := by
    funext w
    unfold incident
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by dsimp; grind
  rw [h]
  dsimp only
  refine ⟨ip.sub im,?_⟩
  rw [integral_sub ip im,ep,em,← mul_sub,← integral_sub hi.pos_part hi.neg.pos_part]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun e => by simp only [Pi.neg_apply]; grind

end SparseLaw.Slope.Joint
