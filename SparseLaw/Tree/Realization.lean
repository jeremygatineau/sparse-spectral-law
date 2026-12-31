module

public import SparseLaw.Tree.Stationary
public import SparseLaw.Tree.Uniqueness

@[expose] public section


/-! Stationary messages on the Poisson tree, and independence of the realization.

`stationary d q η` is a measurable solution of X = V/(q + U V) on the Poisson tree, one for each pair
of positive parameters. Its inputs at the root form a stationary law (`inputs_law`), so one
probability space carries a `Family` for all parameters.

The stationary law is unique. So the joint law of the two inputs is the same in every realization
(`Law.pair`), and with it the integral of every function of (U, V). In particular the mean and the
radial function of a family are the numbers `mean d q η` and `regularized d q η`. It is enough to
prove theorems about them on the tree. -/
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace SparseLaw.Stationary
open PoissonMoments PoissonLaw Stationary.Tree

variable {d : ℝ≥0} {q η : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! ### Uniqueness -/

private lemma Law.pair_self {p : Inputs Ω} (L : Law μ d q η p) :
    μ.map (fun w => (p.U w, p.V w)) = inputPair d η ⟨μ.map (p.X q), inferInstance⟩ := by
  have mu := L.copies.aemeasurable_fst
  have mv := L.copies.aemeasurable_snd
  rw [(indepFun_iff_map_prod_eq_prod_map_map mu mv).mp L.independent, L.copies.map_eq,
    L.mix.map_eq L.measurable L.iid L.children inferInstance]
  rfl

omit [IsProbabilityMeasure μ] in
private lemma Law.inputs {p : Inputs Ω} (L : Law μ d q η p) :
    AEMeasurable (fun w => (p.U w, p.V w)) μ :=
  L.copies.aemeasurable_fst.prodMk L.copies.aemeasurable_snd

/-- The message law of any stationary law is a fixed point. -/
theorem Law.fixed {p : Inputs Ω} (L : Law μ d q η p) : Fixed d q η (μ.map (p.X q)) :=
  ⟨inferInstance, (ae_map_iff (L.children 0).aemeasurable_snd measurableSet_Ici).mpr L.nonneg, by
    rw [← L.pair_self, AEMeasurable.map_map_of_aemeasurable (measurable_message q).aemeasurable
      L.inputs]
    rfl⟩

/-- The joint law of the inputs is determined by any fixed law. -/
theorem Law.pair {p : Inputs Ω} (L : Law μ d q η p) (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η)
    {ν : Measure ℝ} (F : Fixed d q η ν) :
    μ.map (fun w => (p.U w, p.V w)) = inputPair d η ⟨ν, F.prob⟩ := by
  obtain rfl := Fixed.unique hd hq he L.fixed F
  exact L.pair_self

/-- The first moment does not depend on the realization of the stationary law. -/
theorem Family.mean_eq (P : Family μ d) (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) :
    P.mean q η = Stationary.mean d q η := by
  rw [(P.law q η hq he).fixed.mean_eq hd hq he]
  exact (integral_map ((P.law q η hq he).children 0).aemeasurable_snd
    (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable).symm

/-- The regularized radial distribution function F_η(q) of the stationary law.
Only the values at positive parameters are used. -/
def regularized (d : ℝ≥0) (q η : ℝ) : ℝ := by
  classical
  exact if h : ∃ ν, Fixed d q η ν then
    1 - ∫ z, z.1 * z.2 / (q + z.1 * z.2) ∂(inputPair d η ⟨h.choose, h.choose_spec.prob⟩)
  else 0

/-- The radial function does not depend on the realization of the stationary law. -/
theorem Family.regularized_eq (P : Family μ d) (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) :
    P.regularized q η = Stationary.regularized d q η := by
  have L := P.law q η hq he
  have ex : ∃ ν, Fixed d q η ν := ⟨_, L.fixed⟩
  rw [Stationary.regularized, dite_eq_left ex, ← L.pair hd hq he ex.choose_spec,
    integral_map L.inputs (Measurable.aestronglyMeasurable (by fun_prop))]
  rfl

/-! ### The realization on the tree -/

/-- A single measurable representative for the stationary message.
Only its values at positive parameters are specified. -/
def Tree.stationary (d : ℝ≥0) (q η : ℝ) : Env → ℝ :=
  Classical.epsilon fun x : Env → ℝ => Measurable x ∧ Fixed d q η ((poisson d).map x) ∧
    x =ᵐ[poisson d] step offspring d q η x x

/-- The inputs at the root for the stationary message. -/
def Tree.inputs (d : ℝ≥0) (q η : ℝ) : Inputs Env :=
  let x := stationary d q η
  ⟨branchInput offspring d η false x, branchInput offspring d η true x, childMessage x⟩

variable (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η)
include hd hq he

/-- The stationary message is measurable, has a fixed law and solves the equation. -/
lemma Tree.stationary_spec :
    let x := stationary d q η
    Measurable x ∧ Fixed d q η ((poisson d).map x) ∧ x =ᵐ[poisson d] step offspring d q η x x := by
  obtain ⟨x, mx, F, e, _⟩ := common_limit hd hq he
  exact Classical.epsilon_spec (p := fun x : Env → ℝ => Measurable x ∧
    Fixed d q η ((poisson d).map x) ∧ x =ᵐ[poisson d] step offspring d q η x x) ⟨x, mx, F, e⟩

/-- The stationary message is the output of its inputs. -/
lemma Tree.stationary_eq : stationary d q η =ᵐ[poisson d] (inputs d q η).X q :=
  (stationary_spec hd hq he).2.2

/-- The inputs at the root satisfy the hypotheses of a stationary law. -/
lemma Tree.inputs_law : Law (poisson d) d q η (inputs d q η) := by
  obtain ⟨mx, F, -⟩ := stationary_spec hd hq he
  have e := stationary_eq hd hq he
  have S := (root_step d η mx).2
  refine ⟨{ S with children := fun i => (S.children i).trans (.of_ae_eq mx.aemeasurable e) }, ?_⟩
  filter_upwards [ae_of_ae_map mx.aemeasurable F.nonneg, e] with w h e using h.trans_eq e

omit hq he in
/-- The stationary laws on the tree, for all parameters. -/
def Tree.realization : Family (Tree.poisson d) d := ⟨Tree.inputs d, fun _ _ => Tree.inputs_law hd⟩

omit hq he in
/-- One probability space carries stationary laws for all parameters. -/
theorem Tree.family : Nonempty (Family (Tree.poisson d) d) := ⟨Tree.realization hd⟩

/-- The mean of the stationary message. -/
lemma Tree.stationary_mean : (∫ w, stationary d q η w ∂poisson d) = mean d q η := by
  rw [integral_congr_ae (stationary_eq hd hq he)]
  exact (realization hd).mean_eq hd hq he

end SparseLaw.Stationary
