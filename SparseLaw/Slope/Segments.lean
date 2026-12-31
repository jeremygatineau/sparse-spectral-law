module

public import SparseLaw.Slope.WeakInverse
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section


/-! # Averaging the two independent Poisson sums along a segment

Mix the input laws before drawing the counts. The same point of the
segment is used for both sums. After averaging, independence of the two
sums is neither asserted nor needed.
-/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
open PoissonLaw Survival
local notation "E" => ENNReal.ofReal
abbrev UnitSeg := Icc (0:ℝ) 1

def blend (a c : RealLaw) (u : UnitSeg) : RealLaw :=
  ⟨E (1-u) • a.law + E u • c.law,by
    constructor
    rw [add_apply,smul_apply,smul_apply,measure_univ,measure_univ,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr u.2.2) u.2.1,sub_add_cancel,ENNReal.ofReal_one]⟩

variable {a c : RealLaw} (ha : ∀ᵐ x ∂a.law, 0 ≤ x) (hc : ∀ᵐ x ∂c.law, 0 ≤ x)

include ha hc in
lemma blend_nn (u : UnitSeg) : ∀ᵐ x ∂(blend a c u).law, 0 ≤ x :=
  ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure ha _,Measure.ae_smul_measure hc _⟩

include ha hc in
lemma Close.segment {μ : Measure ℝ} {ε : ℝ} (A : Close a.law μ ε)
    (C : Close c.law μ ε) (u : UnitSeg) : Close (blend a c u).law μ ε := by
  intro K k f m i l
  have ia : Integrable f a.law := .of_bound m.aestronglyMeasurable K (ha.mono i)
  have ic : Integrable f c.law := .of_bound m.aestronglyMeasurable K (hc.mono i)
  have v := sub_nonneg.mpr u.2.2
  have w := u.2.1
  unfold blend
  dsimp
  rw [integral_add_measure (ia.smul_measure ENNReal.ofReal_ne_top)
    (ic.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal v,ENNReal.toReal_ofReal w,smul_eq_mul,smul_eq_mul]
  have h (x y z : ℝ) : (1-u)*x+u*y-z = (1-u)*(x-z)+u*(y-z) := by ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg v,abs_of_nonneg w]
  exact (add_le_add (mul_le_mul_of_nonneg_left (A k f m i l) v)
    (mul_le_mul_of_nonneg_left (C k f m i l) w)).trans_eq (by ring)

lemma measurable_pair {α : Type} [MeasurableSpace α] {μ ν : α → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (m : Measurable μ) (n : Measurable ν) : Measurable fun i => (μ i).prod (ν i) :=
  ProbabilityMeasure.measurable_fun_prod.comp
    ((m.subtype_mk (p := IsProbabilityMeasure) (h := fun _ => inferInstance)).prodMk (n.subtype_mk (p := IsProbabilityMeasure) (h := fun _ => inferInstance)))

lemma measurable_compound (r d : ℝ≥0) (a c : RealLaw) :
    Measurable fun u => (compound r d 0 (blend a c u)).law := by
  have m : Measurable fun u => (blend a c u).law := by
    refine Measure.measurable_of_measurable_coe _ fun s _ => ?_
    simp only [blend,add_apply,smul_apply,smul_eq_mul]
    fun_prop
  have L (n : ℕ) : Measurable fun u => sumLaw d (blend a c u) n := by
    induction n with
    | zero =>
      have z : inputSum d 0 0 = fun _ => 0 := by ext; simp [inputSum,PoissonMoments.input]
      simp only [sumLaw,z,Measure.map_const,measure_univ]
      exact measurable_const
    | succ n ih =>
      simp only [sumLaw_succ]
      exact (Measure.measurable_map _ (by fun_prop)).comp (measurable_pair ih m)
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [compound,block,Measure.sum_apply _ hs,smul_apply,smul_eq_mul]
  exact Measurable.tsum fun n => measurable_const.mul ((Measure.measurable_coe hs).comp (L n))

lemma measurable_inputs (d : ℝ≥0) (a c : RealLaw) :
    Measurable fun u => (mixture d 0 (blend a c u)).law :=
  measurable_compound d d a c

def pairs (d : ℝ≥0) (a c : RealLaw) : Kernel UnitSeg (ℝ × ℝ) :=
  ⟨fun u => let m := (mixture d 0 (blend a c u)).law; m.prod m,
    measurable_pair (measurable_inputs d a c) (measurable_inputs d a c)⟩

instance (d : ℝ≥0) (a c : RealLaw) : IsMarkovKernel (pairs d a c) :=
  ⟨fun _ => by unfold pairs; dsimp; infer_instance⟩

namespace Base
variable (b : Base) (ρ : Measure UnitSeg) [IsProbabilityMeasure ρ]

def avg (ha : ∀ᵐ x ∂a.law, 0 ≤ x) (hc : ∀ᵐ x ∂c.law, 0 ≤ x) (p : ℝ) (hp : 0 < p)
    (ρ : Measure UnitSeg) [IsProbabilityMeasure ρ] : Probe b where
  q := p
  hq := hp
  pair := (pairs b.d a c ∘ₖ Kernel.const Unit ρ) ()
  prob := by infer_instance
  nn := by
    rw [Kernel.comp_apply,Kernel.const_apply,ae_iff,Measure.bind_apply _ (pairs b.d a c).measurable.aemeasurable]
    · exact lintegral_eq_zero_of_ae_eq_zero (.of_forall fun u =>
        ae_iff.mp (b.insertLaw _ (blend_nn ha hc u) p hp).nn)
    · exact ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_const measurable_snd)).compl

lemma average (p : ℝ) (hp : 0 < p) {F : ℝ × ℝ → ℝ}
    (i : Integrable F (b.avg ha hc p hp ρ).pair) :
    (∫ z, F z ∂(b.avg ha hc p hp ρ).pair) =
      ∫ u, (∫ z, F z ∂(b.insertLaw _ (blend_nn ha hc u) p hp).pair) ∂ρ :=
  Kernel.integral_comp (η := pairs b.d a c) (κ := Kernel.const Unit ρ) (a := ()) i

end Base
end SparseLaw.Slope.LogInsert
