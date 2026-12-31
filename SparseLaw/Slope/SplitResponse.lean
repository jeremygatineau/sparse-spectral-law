module

public import SparseLaw.Slope.ResponseAction
public import SparseLaw.Slope.ShortForcing

@[expose] public section


/-! # The exact change of the signed equation under deletion of the empty pair -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open Survival PoissonLaw Slightly
variable (L : Lists)

def pair := L.inputs.prod L.inputs
instance : IsProbabilityMeasure L.pair := by unfold pair; infer_instance

lemma pair_nn : ∀ᵐ z ∂L.pair, 0 ≤ z.1 ∧ 0 ≤ z.2 :=
  (Measure.quasiMeasurePreserving_fst.ae L.nn).and (Measure.quasiMeasurePreserving_snd.ae L.nn)

lemma split_mean {f : ℝ × ℝ → ℝ} (i : Integrable f L.pair) :
    (∫ z, f z ∂L.pair) = (1-L.s)^2*f (0,0) + ∫ z, f z ∂L.both := by
  have m : L.pair.real {(0,0)} = (1-L.s)^2 := by
    rw [pair,Measure.real,show ({((0:ℝ),0)} : Set (ℝ × ℝ)) = ({0} : Set ℝ) ×ˢ ({0} : Set ℝ) by simp,
      Measure.prod_prod,L.atom,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by rw [← L.chi]; positivity),sq]
  rw [← integral_add_compl (measurableSet_singleton ((0:ℝ),0)) i,integral_singleton,m,smul_eq_mul]
  rfl

lemma raw_zero (k : Test) (u : ℝ) : L.raw k u (0,0) = k (u-L.shift) := by
  have d := L.dp
  have q := L.hq
  have e : exp u/L.d/L.q = exp u/(L.d*L.q) := by field_simp
  simp only [raw,A,B,same,cross,Q,V,zero_add,mul_zero,zero_mul,add_zero,zero_div,sub_zero]
  rw [e,Real.log_div (exp_pos _).ne' (mul_pos d q).ne',Real.log_exp,shift]
  field_simp

lemma action (k : C1) (u : ℝ) :
    (∫ z, L.d*L.raw k.val u z ∂L.pair) = L.r*k.val (u-L.shift) +
      (1-L.r)*L.data.branch.L (L.shortResponse k).val u := by
  have m : Integrable (L.raw k.val u) L.pair :=
    .of_bound (L.raw_meas _ _).aestronglyMeasurable ‖k.val‖
      (L.pair_nn.mono fun _ h => L.raw_bound _ _ h.1 h.2)
  rw [integral_const_mul,L.split_mean m,L.raw_zero,L.after_length,scale,
    ← mul_assoc (1-L.r),mul_div_cancel₀ _ (sub_pos.mpr L.lt).ne']
  unfold r skipProb
  ring

def source (u : ℝ) (z : ℝ × ℝ) := L.data.load u (z,1)

lemma source_meas (u : ℝ) : Measurable (L.source u) :=
  (L.data.ml u).comp (by fun_prop : Measurable (fun z : ℝ × ℝ => (z,(1:ℝ))))

lemma source_int (u : ℝ) : Integrable (L.source u) L.pair :=
  .of_bound (L.source_meas u).aestronglyMeasurable 2
    (L.pair_nn.mono fun z h => L.data.load_le u (z := (z,1)) h.1 h.2)

lemma source_eq (u : ℝ) :
    (∫ z, L.d*L.source u z ∂L.pair) = (1-L.r)*L.data.forcing.val u := by
  have z : L.source u (0,0) = 0 := by simp [source,Skipped.load,Skipped.b,cross]
  rw [integral_const_mul,L.split_mean (L.source_int u),z,mul_zero,zero_add,Skipped.forcing_val]
  change _ = (1-L.r) * ∫ z, L.source u z.1 ∂(ENNReal.ofReal L.scale • L.both.prod L.gain.law)
  have i : Integrable (L.source u) L.both := (L.source_int u).restrict
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal L.sp.le,
    integral_prod _ (i.comp_fst L.gain.law),← mul_assoc,scale,mul_div_cancel₀ _ (sub_pos.mpr L.lt).ne']
  simp

theorem transformed (k : C1) (e : ∀ u,
    k.val u - (∫ z, L.d*L.raw k.val u z ∂L.pair) = ∫ z, L.d*L.source u z ∂L.pair) :
    L.data.branch.system 1 (L.shortResponse k) = L.data.forcing := by
  apply C1.ext
  intro u
  have j := e u
  rw [L.action,L.source_eq] at j
  rw [Branch.system_val,one_mul,short_val,sub_eq_iff_eq_add,div_eq_iff (sub_pos.mpr L.lt).ne']
  linarith only [j]

end SparseLaw.Slope.LogInsert.Lists
