module

public import SparseLaw.Slope.JointList
public import SparseLaw.Slope.LiveLaw

@[expose] public section


/-! # Updating a coupling with common zero indicators -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Joint
open PoissonLaw Stationary Stationary.Tree Survival
local notation "E" => ENNReal.ofReal

def Good (x : Mark) := 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ (x.1 = 0 ↔ x.2 = 0)
def Valid (s : Side) := ∀ i, Good (s.2 i)
def ValidRoot (w : Star) := Valid w.1 ∧ Valid w.2

structure Coupling (a c : RealLaw) where
  law : Measure Mark
  prob : IsProbabilityMeasure law
  left : law.map Prod.fst = a.law
  right : law.map Prod.snd = c.law
  flags : ∀ᵐ x ∂law, Good x
attribute [instance] Coupling.prob

variable {a c y z : RealLaw} {s : ℝ}
theorem start (A : Split s a y) (C : Split s c z) : Nonempty (Coupling a c) := by
  let μ : Measure Mark := E (1-s) • Measure.dirac (0,0) + E s • y.law.prod z.law
  have h : IsProbabilityMeasure μ := by
    constructor
    rw [show μ = _ from rfl,add_apply,smul_apply,smul_apply,measure_univ,measure_univ,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one,← ENNReal.ofReal_add (sub_nonneg.mpr A.le) A.pos.le,
      sub_add_cancel,ENNReal.ofReal_one]
  refine ⟨μ,h,?_,?_,?_⟩
  · unfold μ
    rw [A.law,Measure.map_add _ _ measurable_fst,Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable]
    simp
  · unfold μ
    rw [C.law,Measure.map_add _ _ measurable_snd,Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable]
    simp
  · refine ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure (by simp [Good]) _,Measure.ae_smul_measure ?_ _⟩
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae A.active,
      Measure.quasiMeasurePreserving_snd.ae C.active] with x h k
    exact ⟨h.le,k.le,by simp [h.ne',k.ne']⟩

variable {d : ℝ≥0} {q : ℝ} (π : Coupling a c)

lemma Coupling.side_ok (d : ℝ≥0) : ∀ᵐ s ∂side d π.law, Valid s := by
  have h : ∀ᵐ x ∂envMeasure π.law, ∀ i, Good (x i) := ae_all_iff.mpr fun i =>
    ae_of_ae_map (μ := envMeasure π.law) (measurable_pi_apply i).aemeasurable (p := Good)
      (by rw [envMeasure,infinitePi_eval]; exact π.flags)
  exact Measure.quasiMeasurePreserving_snd.ae h

lemma Coupling.root_ok (d : ℝ≥0) : ∀ᵐ w ∂root d π.law, ValidRoot w :=
  (Measure.quasiMeasurePreserving_fst.ae (π.side_ok d)).and
    (Measure.quasiMeasurePreserving_snd.ae (π.side_ok d))

def total (d : ℝ≥0) (f : Mark → ℝ) (s : Side) :=
  (∑ i ∈ Finset.range s.1, f (s.2 i)) / (d:ℝ)
def field (d : ℝ≥0) (q : ℝ) (f : Mark → ℝ) (w : Star) :=
  message q (total d f w.1,total d f w.2)
def step (d : ℝ≥0) (q : ℝ) (w : Star) :=
  (field d q Prod.fst w,field d q Prod.snd w)

@[fun_prop] lemma mtot (d : ℝ≥0) {f : Mark → ℝ} (m : Measurable f) : Measurable (total d f) := by
  apply measurable_from_prod_countable_right
  intro n
  exact (Finset.measurable_fun_sum (f := fun i (z : ℕ → Mark) => f (z i)) (Finset.range n) (fun i _ => m.comp (measurable_pi_apply i))).div_const (d:ℝ)

@[fun_prop] lemma mfield (d : ℝ≥0) (q : ℝ) {f : Mark → ℝ} (m : Measurable f) :
    Measurable (field d q f) :=
  (measurable_message _).comp (((mtot d m).comp measurable_fst).prodMk ((mtot d m).comp measurable_snd))

@[fun_prop] lemma mstep (d : ℝ≥0) (q : ℝ) : Measurable (step d q) :=
  (mfield d q measurable_fst).prodMk (mfield d q measurable_snd)

lemma Valid.total_good {w : Side} (h : Valid w) (hd : 0 < (d:ℝ)) :
    Good (total d Prod.fst w,total d Prod.snd w) := by
  have a i (_ : i ∈ Finset.range w.1) := (h i).1
  have b i (_ : i ∈ Finset.range w.1) := (h i).2.1
  refine ⟨div_nonneg (Finset.sum_nonneg a) hd.le,div_nonneg (Finset.sum_nonneg b) hd.le,?_⟩
  simp only [total,div_eq_zero_iff,hd.ne',or_false,Finset.sum_eq_zero_iff_of_nonneg a,
    Finset.sum_eq_zero_iff_of_nonneg b]
  exact forall_congr' fun i => forall_congr' fun _ => (h i).2.2

lemma ValidRoot.step_good {w : Star} (h : ValidRoot w) (hd : 0 < (d:ℝ)) (hq : 0 < q) :
    Good (step d q w) := by
  obtain ⟨i,j,_⟩ := h.1.total_good hd
  obtain ⟨l,k,e⟩ := h.2.total_good hd
  have d1 := add_pos_of_pos_of_nonneg hq (mul_nonneg i l)
  have d2 := add_pos_of_pos_of_nonneg hq (mul_nonneg j k)
  refine ⟨div_nonneg l d1.le,div_nonneg k d2.le,?_⟩
  simp only [step,field,message,div_eq_zero_iff,d1.ne',d2.ne',or_false]
  exact e

lemma marginal {f : Mark → ℝ} (m : Measurable f) {u : RealLaw} (e : π.law.map f = u.law)
    (d : ℝ≥0) : (side d π.law).map (total d f) = (mixture d 0 u).law := by
  let F := fun z : ℕ → Mark => fun i => f (z i)
  have mf : Measurable F := measurable_pi_iff.mpr fun i => m.comp (measurable_pi_apply i)
  have h : (envMeasure π.law).map F = iidLaw u := by
    unfold iidLaw
    simp only [← e]
    exact Measure.infinitePi_map_pi (fun _ : ℕ => π.law) (fun _ => m)
  have mg := measurable_inputSum_uncurry d 0
  have g : total d f = (fun z : ℕ × (ℕ → ℝ) => inputSum d 0 z.1 z.2) ∘ Prod.map id F := by
    ext v
    simp [total,F,inputSum,PoissonMoments.input]
  rw [g,← Measure.map_map mg (measurable_id.prodMap mf),side,
    ← Measure.map_prod_map _ _ measurable_id mf,Measure.map_id,h]
  ext t ht
  rw [Measure.map_apply mg ht,Measure.prod_apply (mg ht),lintegral_countable',mixture,
    Measure.sum_apply _ ht]
  refine tsum_congr fun n => ?_
  rw [smul_apply,Measure.map_apply (measurable_inputSum d 0 n) ht,smul_eq_mul,mul_comm]
  rfl

lemma marginal_update {f : Mark → ℝ} (m : Measurable f) {u : RealLaw} (e : π.law.map f = u.law)
    (F : Fixed d q 0 u.law) :
    (root d π.law).map (field d q f) = u.law := by
  have h : field d q f = message q ∘ Prod.map (total d f) (total d f) := rfl
  rw [h,← Measure.map_map (measurable_message _) ((mtot _ m).prodMap (mtot _ m)),root,
    ← Measure.map_prod_map _ _ (mtot _ m) (mtot _ m),marginal π m e]
  exact F.equation

def Coupling.next (hd : 0 < (d:ℝ)) (hq : 0 < q) (A : Fixed d q 0 a.law)
    (C : Fixed d q 0 c.law) : Coupling a c where
  law := (root d π.law).map (step d q)
  prob := (Measure.isProbabilityMeasure_map_iff (mstep d q).aemeasurable).mpr inferInstance
  left := by
    rw [Measure.map_map measurable_fst (mstep _ _)]
    exact marginal_update π measurable_fst π.left A
  right := by
    rw [Measure.map_map measurable_snd (mstep _ _)]
    exact marginal_update π measurable_snd π.right C
  flags := (ae_map_iff (mstep d q).aemeasurable (by
    simp only [Good]
    measurability)).mpr ((π.root_ok d).mono fun _ h => h.step_good hd hq)

end SparseLaw.Slope.Joint
