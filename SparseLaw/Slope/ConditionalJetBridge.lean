module

public import SparseLaw.Slope.ConditionalJetStationary
public import SparseLaw.Slope.CornerTrial
public import SparseLaw.Slope.Geometric

@[expose] public section


/-! # The selected mean-one law at the first branch

Expand the normalized equation in the two independent thinned counts.
Remove the empty numerator and isolate (1,0) before summing lengths.
-/
open MeasureTheory ProbabilityTheory Set Finset Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner.Trial
open PoissonLaw Stationary Slightly Slightly.ConditionalJet
local notation "E" => ENNReal.ofReal
variable {d : ℝ≥0} {D : ℝ} (T : Trial d D)

def params : Parameters where
  d := d
  s := s d
  hd := T.hd
  hs := sp T.hd
  eq := by
    unfold s
    rw [show -((d:ℝ)*(1-chi d)) = (d:ℝ)*(chi d-1) by ring,← (chi_spec T.hd).2.1]

lemma intensity : T.params.intensity = d*(s d).toNNReal := by
  ext
  rw [NNReal.coe_mul,Real.coe_toNNReal _ (sp T.hd).le]
  rfl

def lists := (iidLaw T.Z).prod (iidLaw T.Z)
instance : IsProbabilityMeasure T.lists := by unfold lists; infer_instance

def vertex (k : ℕ × ℕ) : Parameters.Lists → ℝ :=
  (PoissonLaw.update T.q T.δ ∘ Prod.swap) ∘
    Prod.map (inputSum d 0 k.1) (inputSum d 0 k.2)

lemma vertex_meas (k) : Measurable (T.vertex k) :=
  ((PoissonLaw.measurable_update _ _).comp measurable_swap).comp
    ((measurable_inputSum _ _ _).prodMap (measurable_inputSum _ _ _))

def branchLaw : Measure ℝ := Measure.sum fun k : ℕ × ℕ =>
  E (T.params.count k) • T.lists.map (T.vertex k)

lemma expansion : T.X.law = Measure.sum fun k : ℕ × ℕ =>
    E (poissonWeight T.params.intensity k.1 * poissonWeight T.params.intensity k.2) •
      T.lists.map (T.vertex k) := by
  have e : T.U.law = Measure.sum (block T.params.intensity d 0 T.Z) := by
    rw [T.intensity]
    exact T.xp.thin d 0
  have f := (PoissonLaw.measurable_update (T.q:ℝ) T.δ).comp measurable_swap
  have h : T.X.law = (T.U.law.prod T.U.law).map (PoissonLaw.update T.q T.δ ∘ Prod.swap) := by
    rw [← Measure.map_map (PoissonLaw.measurable_update _ _) measurable_swap,Measure.prod_swap]
    exact T.normalized.2.symm
  let : ∀ i, IsFiniteMeasure (block T.params.intensity d 0 T.Z i) := fun i => by
    unfold block
    constructor
    rw [smul_apply, smul_eq_mul,Measure.map_apply (measurable_inputSum _ _ _) MeasurableSet.univ,preimage_univ,measure_univ,mul_one]
    exact measure_lt_top _ _
  rw [h,e,Measure.prod_sum,Measure.map_sum f.aemeasurable]
  congr 1
  funext k
  rw [block,block,Measure.prod_smul_left,Measure.prod_smul_right,Measure.map_smul _ f.aemeasurable,
    Measure.map_smul _ f.aemeasurable,smul_smul,poissonMeasure_singleton_eq,
    poissonMeasure_singleton_eq,← ENNReal.ofReal_mul poissonWeight_nonneg,
    Measure.map_prod_map _ _ (measurable_inputSum _ _ _) (measurable_inputSum _ _ _),
    Measure.map_map f ((measurable_inputSum _ _ _).prodMap (measurable_inputSum _ _ _))]
  rfl

lemma empty (j : ℕ) : T.lists.map (T.vertex (0,j)) = Measure.dirac 0 := by
  have e : T.vertex (0,j) = fun _ => 0 := by
    funext z
    simp [vertex,inputSum,PoissonMoments.input,PoissonLaw.update]
  rw [e,Measure.map_const]
  simp

lemma single : T.lists.map (T.vertex (1,0)) = T.Z.law.map (dilate d T.q) := by
  let G (z : Parameters.Lists) := z.1 0
  have m : Measurable G := (measurable_pi_apply _).comp measurable_fst
  have h : T.lists.map G = T.Z.law := by
    unfold lists G
    change (_ : Measure Parameters.Lists).map ((fun z : ℕ → ℝ => z 0) ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_pi_apply _) measurable_fst,Measure.map_fst_prod]
    simp [iidLaw,infinitePi_eval]
  have e : T.vertex (1,0) = dilate d T.q ∘ G := by
    funext z
    simp [vertex,inputSum,PoissonMoments.input,PoissonLaw.update,G,dilate]
    ring
  rw [e,← Measure.map_map (by unfold dilate; fun_prop) m,h]

lemma detach_normalized :
    T.Z.law = E (1-T.params.r) • T.branchLaw +
      E T.params.r • T.Z.law.map (dilate d T.q) := by
  apply cancel_scale (sp T.hd)
  apply cancel_zero (x := 1 - s d)
  rw [← T.xp.law,T.expansion]
  ext A hA
  let p := poissonWeight T.params.intensity
  let F (k : ℕ × ℕ) := (T.lists.map (T.vertex k)) A
  let U (k : ℕ × ℕ) := if k.1 = 0 then E (1-s d) * (E (p k.2) * Measure.dirac (0:ℝ) A) else 0
  let V (k : ℕ × ℕ) := E (T.params.count k) * F k
  let B := (T.Z.law.map (dilate d T.q)) A
  let W (k : ℕ × ℕ) := if k = (1,0) then B else 0
  have e (k : ℕ × ℕ) : E (p k.1 * p k.2) * F k =
      U k + E (s d) * (E (1-T.params.r)*V k + E T.params.r*W k) := by
    rcases k with ⟨i,j⟩
    by_cases a : i = 0
    · subst i
      simp only [F,V,W,U,p,T.empty,T.params.first,Parameters.count,true_or,ite_true,
        Prod.mk.injEq,zero_ne_one,false_and,ite_false,ENNReal.ofReal_zero,zero_mul,mul_zero,
        add_zero,ENNReal.ofReal_mul (sub_nonneg.mpr T.params.survival_lt.le),mul_assoc]
      rfl
    by_cases b : (i,j) = (1,0)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj b
      simp only [F,V,W,U,B,p,T.single,T.params.single,Parameters.count,one_ne_zero,
        false_or,ite_false,ite_true,ENNReal.ofReal_zero,zero_mul,mul_zero,zero_add,
        ENNReal.ofReal_mul T.params.hs.le,mul_assoc]
      rfl
    simp only [U,V,W,a,b,ite_false,zero_add,mul_zero,add_zero,← mul_assoc]
    rw [← ENNReal.ofReal_mul (sp T.hd).le,show s d * (1-T.params.r) = T.params.mass from rfl,← ENNReal.ofReal_mul T.params.mp.le]
    congr 2
    simp only [Parameters.count,a,b,ite_false,false_or]
    exact (mul_div_cancel₀ _ T.params.mp.ne').symm
  have u : ∑' k, U k = E (1-s d) * Measure.dirac (0:ℝ) A := by
    rw [tsum_prod',tsum_comm]
    simp only [U]
    simp only [tsum_ite_eq]
    simp [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,p,
      ← poissonMeasure_singleton_eq,tsum_poissonMeasure_singleton]
  have w : ∑' k, W k = B := by simp [W]
  simp only [Measure.sum_apply _ hA,smul_apply,smul_eq_mul,add_apply,branchLaw]
  change (∑' k : ℕ × ℕ, E (p k.1 * p k.2)*F k) =
    E (1-s d) * Measure.dirac (0:ℝ) A + E (s d) * (E (1-T.params.r)*(∑' k, V k) + E T.params.r*B)
  rw [← u,← w,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← tsum_add,
    ← ENNReal.tsum_mul_left,← tsum_add]
  exact tsum_congr e

end SparseLaw.Slope.Survival.Corner.Trial
