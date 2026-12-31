module

public import SparseLaw.Slope.Drift
public import SparseLaw.Slope.PoissonHarmonic
public import SparseLaw.Slope.WeightedMaximum

@[expose] public section


/-! # The actual harmonic transition for unrestricted counts

Every nontrivial finite fixed law yields a probability kernel on the
next mark and the sign. The same opposite branch is available at every
positive test mark, including when the law is diffuse.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Base
open PoissonLaw Stationary Survival
local notation "E" => ENNReal.ofReal

variable (b : Base) {t : ℝ}

def h (t : ℝ) := H b.d b.a t
def plus (t : ℝ) (z : ℝ × ℝ) := (A b.d b.q 1 z.1 z.2 t,(1:ℝ))
def minus (t : ℝ) (z : ℝ × ℝ) := (B b.d b.q 1 z.1 z.2 t,(-1:ℝ))
def left (t : ℝ) (z : ℝ × ℝ) := E (b.d*same b.d b.q 1 z.1 z.2 t) * b.h (b.plus t z).1
def right (t : ℝ) (z : ℝ × ℝ) := E (b.d*cross b.d b.q 1 z.1 z.2 t) * b.h (b.minus t z).1

def P (t : ℝ) := (b.h t)⁻¹ •
  ((b.pair.withDensity (b.left t)).map (b.plus t) +
    (b.pair.withDensity (b.right t)).map (b.minus t))

lemma hm : Measurable b.h :=
  (show Measurable (fun z : ℝ × ℝ => E (kernel b.d z.1 z.2)) by unfold kernel; fun_prop).lintegral_prod_right'
lemma mp (t : ℝ) : Measurable (b.plus t) := by unfold plus A Q V; fun_prop
lemma mm (t : ℝ) : Measurable (b.minus t) := by unfold minus B Q V; fun_prop
lemma ml (t : ℝ) : Measurable (b.left t) := by
  exact (show Measurable (fun z : ℝ × ℝ => E (b.d*same b.d b.q 1 z.1 z.2 t)) by
    unfold same Q V; fun_prop).mul (b.hm.comp (b.mp t).fst)
lemma mr (t : ℝ) : Measurable (b.right t) := by
  exact (show Measurable (fun z : ℝ × ℝ => E (b.d*cross b.d b.q 1 z.1 z.2 t)) by
    unfold cross Q V; fun_prop).mul (b.hm.comp (b.mm t).fst)

lemma active : b.a.law (Ioi 0) ≠ 0 := by
  obtain ⟨s,z,l⟩ := split_exists b.law.nonneg b.nz
  have e : z.law (Ioi 0) = 1 := (prob_compl_eq_zero_iff measurableSet_Ioi).mp (ae_iff.mp l.active)
  rw [l.law]
  simp [e,l.pos]

lemma hp (ht : 0 < t) : 0 < b.h t := H_pos b.dp ht b.active
lemma hf (ht : 0 ≤ t) : b.h t ≠ ∞ :=
  ((H_bound b.dp b.law.nonneg ht).trans_lt ENNReal.ofReal_lt_top).ne

lemma fixed : (inputPair b.d 0 b.a).map (update b.q 1) = b.a.law := by
  have e : update b.q 1 = message b.q := by ext; simp [update,message]
  rw [e]; exact b.law.equation

theorem probability (ht : 0 < t) : IsProbabilityMeasure (b.P t) := by
  have e : ∫⁻ z, b.left t z + b.right t z ∂b.pair = b.h t := by
    simpa only [action,pow_one] using! poisson_harmonic b.dp b.hq b.law.nonneg ht b.fixed
  constructor
  rw [P,smul_apply,smul_eq_mul,add_apply,Measure.map_apply (b.mp _) MeasurableSet.univ,
    Measure.map_apply (b.mm _) MeasurableSet.univ,preimage_univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,← lintegral_add_left (b.ml t),e,
    ENNReal.inv_mul_cancel (b.hp ht).ne' (b.hf ht.le)]

theorem states (ht : 0 < t) : ∀ᵐ z ∂b.P t, 0 < z.1 ∧ |z.2| = 1 := by
  have hd := b.dp
  have hq := b.hq
  have m : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ |z.2| = 1} :=
    by
      simp only [ofPred_and]
      exact (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_eq_fun (show Measurable (fun z : ℝ × ℝ => |z.2|) from continuous_snd.abs.measurable) measurable_const)
  refine Measure.ae_smul_measure ?_ _
  rw [ae_add_measure_iff,ae_map_iff (b.mp _).aemeasurable m,
    ae_map_iff (b.mm _).aemeasurable m,ae_withDensity_iff (b.ml _),ae_withDensity_iff (b.mr _)]
  constructor
  · filter_upwards [b.nn] with z hz _
    obtain ⟨i,j⟩ := hz
    exact ⟨by unfold plus A Q V; dsimp; positivity,by simp [plus]⟩
  · filter_upwards [b.nn] with z hz h
    obtain ⟨i,j⟩ := hz
    rcases j.eq_or_lt with e|p
    · simp [right,cross,← e] at h
    exact ⟨by unfold minus B Q V; dsimp; positivity,by simp [minus]⟩

private lemma pick : ∃ z ∈ b.pair.support, 0 ≤ z.1 ∧ 0 < z.2 := by
  have e : b.pair (message b.q ⁻¹' Ioi 0) ≠ 0 := by
    have m : b.pair.map (message b.q) = b.a.law := b.law.equation
    rw [← Measure.map_apply (measurable_message _) measurableSet_Ioi,m]
    exact b.active
  have s : ∀ᵐ z ∂b.pair, z ∈ b.pair.support := Measure.support_mem_ae
  obtain ⟨z,h,m,i,j⟩ := ((frequently_ae_mem_iff.mpr e).and_eventually (s.and b.nn)).exists
  refine ⟨z,m,i,j.lt_of_ne ?_⟩
  intro bad
  simp [message,← bad] at h

theorem support :
    ∃ a > 0, ∀ t > 0, (opposite 1 a b.d t,-1) ∈ (b.P t).support := by
  obtain ⟨z,hz,i,j⟩ := b.pick
  have hd := b.dp
  have hq := b.hq
  refine ⟨b.q/z.2+z.1,by positivity,?_⟩
  intro t ht
  have e : b.minus t z = (opposite 1 (b.q/z.2+z.1) b.d t,-1) := by
    unfold minus opposite B Q V
    congr 1
    field_simp
    ring
  have c : ContinuousAt (b.minus t) z := by
    unfold minus B Q V
    fun_prop (disch := positivity)
  rw [← e,Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨O,sub,op,m⟩ := mem_nhds_iff.mp hU
  apply lt_of_lt_of_le _ (measure_mono sub)
  rw [P,smul_apply,smul_eq_mul,add_apply,Measure.map_apply (b.mm t) op.measurableSet]
  refine pos_of_ne_zero (mul_ne_zero (ENNReal.inv_pos.mpr (b.hf ht.le)).ne' (ne_of_gt ?_))
  apply lt_of_lt_of_le _ (le_add_self)
  let A := b.minus t ⁻¹' O
  have high := (Measure.mem_support_iff_forall _).mp hz
    (A ∩ {w | 0 < w.2}) (inter_mem (c.preimage_mem_nhds (op.mem_nhds m))
      (continuousAt_snd.preimage_mem_nhds (Ioi_mem_nhds j)))
  by_contra! n
  have miss := (ae_withDensity_iff (b.mr t) (μ := b.pair) (p := fun w => w ∉ A)).mp
    (measure_eq_zero_iff_ae_notMem.mp (le_bot_iff.mp n))
  obtain ⟨w,⟨u,p⟩,r,l,k⟩ :=
    ((frequently_ae_mem_iff.mpr high.ne').and_eventually (miss.and b.nn)).exists
  have g : 0 < w.2 := p
  apply r _ u
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by unfold cross Q V; positivity)).ne'
    (b.hp (by unfold minus B Q V; dsimp; positivity)).ne'

end SparseLaw.Slope.LogInsert.Base
