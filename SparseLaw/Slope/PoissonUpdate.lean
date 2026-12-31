module

public import SparseLaw.Slope.CompoundLog

@[expose] public section


/-! # The shortened Poisson update on arbitrary positive input laws

First remove the zero atom, then the event with just one child and
nothing opposite. Only the survival equation for the mass is used.
The input law need not solve the recursion.
-/
open MeasureTheory Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open PoissonLaw Survival Stationary
local notation "E" => ENNReal.ofReal
variable (L : Lists)

lemma sl : L.s ≤ 1 := sub_nonneg.mp (L.chi ▸ (exp_pos _).le)

def withZero : RealLaw :=
  ⟨E (1-L.s) • Measure.dirac 0 + E L.s • L.z.law,by
    constructor
    rw [add_apply,smul_apply,smul_apply,measure_univ,measure_univ,smul_eq_mul,smul_eq_mul,
      mul_one,mul_one,← ENNReal.ofReal_add (sub_nonneg.mpr L.sl) L.hs.le,sub_add_cancel,
      ENNReal.ofReal_one]⟩

lemma split : Split L.s L.withZero L.z := ⟨L.hs,L.sl,L.live,rfl⟩
lemma full_nn : ∀ᵐ x ∂L.withZero.law, 0 ≤ x :=
  ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure (by simp) _,
    Measure.ae_smul_measure (L.live.mono fun _ t => t.le) _⟩

def positive := (L.split.positive_inputs L.dp L.surv).choose

lemma positive_split : Split L.s (mixture L.d 0 L.withZero) L.positive :=
  (L.split.positive_inputs L.dp L.surv).choose_spec.1

def direct : RealLaw :=
  ⟨((mixture L.d 0 L.withZero).law.prod L.positive.law).map (message L.q),
    (Measure.isProbabilityMeasure_map_iff (measurable_message _).aemeasurable).mpr inferInstance⟩

lemma direct_pos : ∀ᵐ x ∂L.direct.law, 0 < x := by
  refine (ae_map_iff (measurable_message L.q).aemeasurable measurableSet_Ioi).mpr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (input_nn L.d le_rfl L.full_nn),
    Measure.quasiMeasurePreserving_snd.ae L.positive_split.active] with z h j
  have q := L.hq
  exact div_pos j (by positivity)

lemma separate :
    Segment.output L.d L.q L.withZero =
      E (1-L.s) • Measure.dirac 0 + E L.s • L.direct.law :=
  map_right _ (measurable_message _) (by simp [message]) L.positive_split

theorem detached :
    ∃ o : RealLaw, branch L.d L.q L.s L.z L.positive = E (L.s*(1-L.r)) • o.law ∧
      L.direct.law = E (1-L.r) • o.law + E L.r • L.z.law.map (dilate L.d L.q) :=
  normalize_detached L.split L.hd L.surv rfl L.positive_split
    (L.split.positive_inputs L.dp L.surv).choose_spec.2

def vertex := L.detached.choose

lemma vertex_eq : branch L.d L.q L.s L.z L.positive = E (L.s*(1-L.r)) • L.vertex.law :=
  L.detached.choose_spec.1

lemma direct_eq :
    L.direct.law = E (1-L.r) • L.vertex.law + E L.r • L.z.law.map (dilate L.d L.q) :=
  L.detached.choose_spec.2

lemma vertex_pos : ∀ᵐ x ∂L.vertex.law, 0 < x := by
  have t := L.direct_pos
  rw [L.direct_eq,ae_add_measure_iff] at t
  have j := t.1
  rw [ae_iff,smul_apply,smul_eq_mul,mul_eq_zero] at j
  exact ae_iff.mpr (j.resolve_left (ENNReal.ofReal_pos.mpr (sub_pos.mpr L.lt)).ne')

def combine (z : ℝ × ℝ) := z.1*z.2
lemma combine_meas : Measurable combine := measurable_fst.mul measurable_snd

def update : RealLaw := ⟨(L.vertex.law.prod L.gain.law).map combine,
  (Measure.isProbabilityMeasure_map_iff combine_meas.aemeasurable).mpr inferInstance⟩

lemma update_pos : ∀ᵐ x ∂L.update.law, 0 < x := by
  refine (ae_map_iff combine_meas.aemeasurable measurableSet_Ioi).mpr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae L.vertex_pos,
    Measure.quasiMeasurePreserving_snd.ae L.gain_pos] with z x y using mul_pos x y

end SparseLaw.Slope.LogInsert.Lists
