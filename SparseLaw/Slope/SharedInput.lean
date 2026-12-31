module

public import SparseLaw.Slope.Geometric

@[expose] public section


/-! # Thinning a common finite vector of positive indicators

For every linear projection the vector sum is the scalar compound
Poisson sum of the projected marks. Apply the same characteristic
exponent as for one price. No independence across prices is assumed.
-/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Shared
open PoissonLaw Stationary
local notation "E" => ENNReal.ofReal

abbrev Marks (I : Type) := I → ℝ
variable {I : Type} [Fintype I] {s : ℝ}

def total (d : ℝ≥0) (n : ℕ) (w : ℕ → Marks I) : Marks I :=
  (d:ℝ)⁻¹ • ∑ j ∈ Finset.range n, w j

omit [Fintype I] in
lemma mtot (d : ℝ≥0) (n : ℕ) : Measurable (total (I := I) d n) := by
  unfold total
  fun_prop

def part (r d : ℝ≥0) (A : Measure (Marks I)) [IsProbabilityMeasure A] (n : ℕ) :=
  poissonMeasure r {n} • (Measure.infinitePi (fun _ : ℕ => A)).map (total d n)

def rest (r d : ℝ≥0) (A : Measure (Marks I)) [IsProbabilityMeasure A] (j : ℕ) :=
  Measure.sum fun n => part r d A (n+j)

def sums (r d : ℝ≥0) (A : Measure (Marks I)) [IsProbabilityMeasure A] := rest r d A 0

variable (A : Measure (Marks I)) [IsProbabilityMeasure A]

instance prob (r d : ℝ≥0) : IsProbabilityMeasure (sums r d A) := by
  constructor
  simp only [sums,rest,Measure.sum_apply_of_countable,part,Nat.add_zero,smul_apply,
    Measure.map_apply (mtot d _) MeasurableSet.univ,preimage_univ,measure_univ,smul_eq_mul,mul_one]
  exact tsum_poissonMeasure_singleton r

def project (L : StrongDual ℝ (Marks I)) : RealLaw :=
  ⟨A.map L,(Measure.isProbabilityMeasure_map_iff L.continuous.measurable.aemeasurable).mpr inferInstance⟩

lemma projected (r d : ℝ≥0) (L : StrongDual ℝ (Marks I)) :
    (sums r d A).map L = (compound r d 0 (project A L)).law := by
  let f := fun w : ℕ → Marks I => fun i => L (w i)
  have m := L.continuous.measurable
  have mf : Measurable f := measurable_pi_iff.mpr fun i => m.comp (measurable_pi_apply i)
  have h : (Measure.infinitePi (fun _ : ℕ => A)).map f = iidLaw (project A L) :=
    Measure.infinitePi_map_pi (fun _ : ℕ => A) (fun _ => m)
  have e n : L ∘ total d n = inputSum d 0 n ∘ f := by
    ext w
    simp [total,inputSum,PoissonMoments.input,f,div_eq_inv_mul]
  rw [sums,rest,Measure.map_sum m.aemeasurable,compound]
  congr 1
  funext n
  rw [part,Nat.add_zero,Measure.map_smul _ m.aemeasurable,
    Measure.map_map m (mtot d _),e,block,← h,Measure.map_map (measurable_inputSum d 0 n) mf]

variable (Z : Measure (Marks I)) [IsProbabilityMeasure Z]

structure Common (s : ℝ) (A Z : Measure (Marks I)) : Prop where
  pos : 0 < s
  le : s ≤ 1
  active : ∀ᵐ z ∂Z, ∀ i, 0 < z i
  mixture : A = E (1-s) • Measure.dirac 0 + E s • Z

lemma Common.projected {A Z : Measure (Marks I)} [IsProbabilityMeasure A] [IsProbabilityMeasure Z]
    (H : Common s A Z) (L : StrongDual ℝ (Marks I)) :
    (project A L).law = E (1-s) • Measure.dirac 0 + E s • (project Z L).law := by
  have m := L.continuous.measurable
  change A.map L = _ + E s • Z.map L
  rw [H.mixture,Measure.map_add _ _ m,Measure.map_smul _ m.aemeasurable,
    Measure.map_smul _ m.aemeasurable,Measure.map_dirac' m,map_zero]

theorem thinning (H : Common s A Z) (d : ℝ≥0) :
    sums d d A = sums (d*s.toNNReal) d Z := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,projected,projected]
  exact congrArg (fun m : Measure ℝ => charFun m 1)
    (thin_mixture H.pos H.le (H.projected L) d 0)

omit [Fintype I] in
lemma rest_succ (r d : ℝ≥0) (j : ℕ) :
    rest r d Z j = part r d Z j + rest r d Z (j+1) := by
  ext S
  rw [rest,Measure.sum_apply_of_countable,tsum_eq_zero_add' CompleteLattice.summable,
    add_apply,rest,Measure.sum_apply_of_countable,zero_add]
  congr 1
  apply tsum_congr
  intro n
  rw [show n+1+j = n+(j+1) by omega]

omit [Fintype I] in
lemma no_child (r d : ℝ≥0) : part r d Z 0 = E (Real.exp (-r)) • Measure.dirac 0 := by
  have e : total (I := I) d 0 = fun _ => 0 := by ext; simp [total]
  simp [part,e,poissonMeasure_singleton_eq,poissonWeight,Measure.map_const]

omit [Fintype I] in
lemma one_child (r d : ℝ≥0) :
    part r d Z 1 = E (Real.exp (-r)*(r:ℝ)) • Z.map (fun z => (d:ℝ)⁻¹ • z) := by
  have e : total (I := I) d 1 =
      (fun z : Marks I => (d:ℝ)⁻¹ • z) ∘ (fun w : ℕ → Marks I => w 0) := by
    ext; simp [total]
  rw [part,e,← Measure.map_map (by fun_prop) (measurable_pi_apply (X := fun _ : ℕ => Marks I) 0),
    infinitePi_eval]
  simp [poissonMeasure_singleton_eq,poissonWeight]

end SparseLaw.Slope.Survival.Shared
