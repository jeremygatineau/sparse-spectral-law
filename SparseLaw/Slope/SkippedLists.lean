module

public import SparseLaw.Slope.ResidualCounts
public import SparseLaw.Slope.GeometricLimit

@[expose] public section


/-! # The actual residual lists and length above degree one -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
open Slightly PoissonLaw Survival ResidualCounts
local notation "E" => ENNReal.ofReal

structure Lists where
  d : ℝ≥0
  q : ℝ
  s : ℝ
  hd : 1 < (d:ℝ)
  hq : 0 < q
  hs : 0 < s
  surv : s = 1 - exp (-(d*s))
  z : RealLaw
  live : ∀ᵐ x ∂z.law, 0 < x

namespace Lists
variable (L : Lists)
def r := skipProb L.d L.s
def scale := (L.d:ℝ)/(1-L.r)
def gain := Length.law L.r (L.d*L.q)
def single := mark L.d L.z
def both := residualLaw L.d L.s L.z
def w := L.scale * ((1-L.s)^2 * (L.d*L.s))
def total := L.scale * (1-(1-L.s)^2)

lemma dp : 0 < (L.d:ℝ) := zero_lt_one.trans L.hd
lemma chi : exp (-(L.d*L.s)) = 1-L.s := by linarith only [L.surv]
lemma rp : 0 < L.r := by
  unfold r skipProb
  rw [← L.chi]
  have := L.dp
  positivity
lemma lt : L.r < 1 := (extinction_margin L.hd L.hs L.surv).2.1
lemma sp : 0 < L.scale := div_pos L.dp (sub_pos.mpr L.lt)
lemma wp : 0 ≤ L.w := mul_nonneg L.sp.le
  (mul_nonneg (sq_nonneg _) (mul_pos L.dp L.hs).le)
lemma single_pos : ∀ᵐ x ∂L.single.law, 0 < x := mark_pos L.dp L.live
lemma gain_pos : ∀ᵐ x ∂L.gain.law, 0 < x := Length.pos _ (mul_pos L.dp L.hq)

instance : IsFiniteMeasure L.both := by unfold both residualLaw; infer_instance

def inputs := (compound (L.d*L.s.toNNReal) L.d 0 L.z).law
instance : IsProbabilityMeasure L.inputs := (compound _ _ _ _).prob

lemma nn : ∀ᵐ y ∂L.inputs, 0 ≤ y := by
  rw [inputs,input_split,ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (by simp) _,(tail_pos L.dp L.live _).mono fun _ h => h.le⟩

lemma atom : L.inputs {0} = E (1-L.s) := by
  have e := measure_mono_null (show {0} ⊆ {x : ℝ | ¬ 0 < x} by simp)
    (ae_iff.mp (tail_pos L.dp L.live (L.d*L.s.toNNReal)))
  simp [inputs,input_split,e,Real.coe_toNNReal _ L.hs.le,L.chi]

lemma mass : L.both.real univ = 1-(1-L.s)^2 := by
  have e : ({((0:ℝ),0)} : Set (ℝ × ℝ)) = ({0} : Set ℝ) ×ˢ ({0} : Set ℝ) := by simp
  change ((L.inputs.prod L.inputs).restrict {((0:ℝ),0)}ᶜ univ).toReal = _
  rw [Measure.restrict_apply_univ,measure_compl (measurableSet_singleton _)
    (measure_ne_top _ _),measure_univ,e,Measure.prod_prod,L.atom,ENNReal.toReal_sub_of_le,
    ENNReal.toReal_one,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by rw [← L.chi]; positivity),sq]
  · rw [← L.atom,← Measure.prod_prod]
    exact prob_le_one
  · exact ENNReal.one_ne_top

def data : Skipped where
  d := L.d
  q := L.q
  dp := L.dp
  qp := L.hq
  μ := E L.scale • L.both.prod L.gain.law
  finite := Measure.smul_finite _ ENNReal.ofReal_ne_top
  valid := by
    have p : ∀ᵐ z ∂L.both, 0 ≤ z.1 ∧ 0 ≤ z.2 :=
      ae_restrict_of_ae ((Measure.quasiMeasurePreserving_fst.ae L.nn).and
        (Measure.quasiMeasurePreserving_snd.ae L.nn))
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae p,
      Measure.quasiMeasurePreserving_snd.ae L.gain_pos] with z h g using ⟨h.1,h.2,g⟩

lemma data_mass : L.data.μ.real univ = L.total := by
  change ((E L.scale • L.both.prod L.gain.law) univ).toReal = _
  rw [smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal L.sp.le,
    show (univ : Set Residual) = univ ×ˢ univ by simp,Measure.prod_prod,measure_univ (μ := L.gain.law),mul_one]
  exact congrArg (L.scale * ·) L.mass

lemma lower : E L.w • (axes L.single).prod L.gain.law ≤ L.data.μ := by
  have i := ResidualCounts.lower L.dp L.live L.hs.le
  rw [L.chi] at i
  have j := Measure.prod_mono i (le_rfl : L.gain.law ≤ L.gain.law)
  rw [Measure.prod_smul_left] at j
  rw [w,ENNReal.ofReal_mul L.sp.le,← smul_smul]
  exact fun S => mul_le_mul_right (j S) _

end Lists
end SparseLaw.Slope.LogInsert
