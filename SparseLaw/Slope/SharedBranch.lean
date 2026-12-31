module

public import SparseLaw.Slope.SharedInput

@[expose] public section


/-! # The joint first branch

The positive numerator list is common across prices. Separate the
joint update at a single input and an empty opposite list. The
remaining measure has both counts conditioned exactly as at one price.
-/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Shared
open PoissonLaw Stationary Slightly
local notation "E" => ENNReal.ofReal
variable {I : Type} [Fintype I] {d : ℝ≥0} {s : ℝ}
    {A Z : Measure (Marks I)} [IsProbabilityMeasure A] [IsProbabilityMeasure Z]

def update (q : Marks I) (w : Marks I × Marks I) : Marks I :=
  fun i => message (q i) (w.1 i,w.2 i)
omit [Fintype I] in
lemma mup (q : Marks I) : Measurable (update q) :=
  measurable_pi_iff.mpr fun i => (measurable_message _).comp (by fun_prop)

def StationaryAt (d : ℝ≥0) (q : Marks I) (A : Measure (Marks I)) [IsProbabilityMeasure A] :=
  ((sums d d A).prod (sums d d A)).map (update q) = A

variable {q : Marks I} (H : Common s A Z) (F : StationaryAt d q A)

include H F in
lemma survival [Nonempty I] (hd : 0 < (d:ℝ)) (hq : ∀ i, 0 < q i) :
    s = 1 - Real.exp (-(d*s)) := by
  let i := Classical.arbitrary I
  let L : StrongDual ℝ (Marks I) := ContinuousLinearMap.proj i
  have a : Split s (project A L) (project Z L) := by
    refine ⟨H.pos,H.le,?_,H.projected L⟩
    exact (ae_map_iff L.continuous.measurable.aemeasurable measurableSet_Ioi).mpr
      (H.active.mono fun _ h => h i)
  apply a.survival _ hd (hq i)
  refine ⟨(project A L).prob,?_,?_⟩
  · rw [a.law]
    exact ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure (by simp) _,
      Measure.ae_smul_measure (a.active.mono fun _ h => h.le) _⟩
  change (((compound d d 0 (project A L)).law).prod
    (compound d d 0 (project A L)).law).map (message (q i)) = A.map L
  have m := L.continuous.measurable
  rw [← projected A,Measure.map_prod_map _ _ m m,
    Measure.map_map (measurable_message _) (m.prodMap m)]
  exact (Measure.map_map m (mup q)).symm.trans (congrArg (fun μ => Measure.map L μ) F)

def divide (q z : Marks I) := fun i => z i/q i
def dilation (d : ℝ≥0) (q z : Marks I) := fun i => dilate d (q i) (z i)
omit [Fintype I] in
lemma mdiv (q : Marks I) : Measurable (divide q) := by unfold divide; fun_prop
omit [Fintype I] in
lemma mdil (d : ℝ≥0) (q : Marks I) : Measurable (dilation d q) := by
  unfold dilation dilate; fun_prop

def branching (d : ℝ≥0) (q : Marks I) (s : ℝ) (Z : Measure (Marks I)) [IsProbabilityMeasure Z] :=
  let r := d*s.toNNReal
  E (1-s) • (rest r d Z 2).map (divide q) +
    ((rest r d Z 1).prod (rest r d Z 1)).map (update q)

include H F in
theorem unroll (e : s = 1 - Real.exp (-(d*s))) :
    E s • Z = branching d q s Z + (E s*E (skipProb d s)) • Z.map (dilation d q) := by
  let r := d*s.toNNReal
  let B := rest r d Z 1
  have re : (r:ℝ) = d*s := by simp [r,Real.coe_toNNReal _ H.pos.le]
  have u : Real.exp (-r) = 1-s := by rw [re]; linarith
  have i : sums d d A = E (1-s) • Measure.dirac 0 + B := by
    rw [thinning A Z H,sums,rest_succ Z _ _ 0,no_child]
    exact congrArg (fun t => E t • Measure.dirac (0:Marks I) + B) u
  have fin : IsFiniteMeasure B := by
    refine ⟨lt_of_le_of_lt ?_ (measure_lt_top (sums d d A) univ)⟩
    rw [i,add_apply]
    exact le_add_self
  have L : E s • Z = ((sums d d A).prod B).map (update q) := by
    have w : ((sums d d A).prod (sums d d A)).map (update q) = A := F
    have v : (update q) ∘ (fun z : Marks I => (z,0)) = fun _ => 0 := by
      ext; simp [update,message]
    have J := congrArg (fun μ => ((sums d d A).prod μ).map (update q)) i
    replace w := J.symm.trans w
    rw [Measure.prod_add,Measure.prod_smul_right,Measure.map_add _ _ (mup q),
      Measure.map_smul _ (mup q).aemeasurable,Measure.prod_dirac,
      Measure.map_map (mup q) (by fun_prop),v,Measure.map_const,measure_univ,one_smul] at w
    exact cancel_zero (H.mixture.symm.trans w.symm)
  have p : E (1-s)*E (Real.exp (-r)*(r:ℝ)) = E s*E (skipProb d s) := by
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr H.le),← ENNReal.ofReal_mul H.pos.le,u,re,skipProb]
    congr 1
    ring
  have v : update q ∘ (fun z : Marks I => (0,z)) = divide q := by
    ext; simp [divide,update,message]
  have w : divide q ∘ (fun z => (d:ℝ)⁻¹ • z) = dilation d q := by
    ext; simp [divide,dilation,dilate,div_eq_inv_mul,mul_comm,mul_left_comm]
  rw [L,i,Measure.add_prod,Measure.prod_smul_left,Measure.map_add _ _ (mup q),
    Measure.map_smul _ (mup q).aemeasurable,Measure.dirac_prod,
    Measure.map_map (mup q) (by fun_prop),v]
  have j : E (1-s) • B.map (divide q) = (E s*E (skipProb d s)) • Z.map (dilation d q) +
      E (1-s) • (rest r d Z 2).map (divide q) := by
    unfold B
    rw [rest_succ Z _ _ 1,one_child,Measure.map_add _ _ (mdiv q),
      Measure.map_smul _ (mdiv q).aemeasurable,Measure.map_map (mdiv q) (by fun_prop),w,
      smul_add,smul_smul,p]
  rw [j,add_assoc,add_comm]
  rfl

end SparseLaw.Slope.Survival.Shared
