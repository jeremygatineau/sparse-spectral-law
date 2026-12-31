module

public import SparseLaw.Slope.CriticalInverse
public import SparseLaw.Slope.MovingDerivative

@[expose] public section


/-! # Eliminate pure dilations in the signed response equation

If S translates by −log(dq), write f = (k − rSk)/(1−r).
The inverse substitution is the average of f over the geometric
length. It is applied at the output of a branching step.
-/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open Survival PoissonLaw
local notation "E" => ENNReal.ofReal

variable (L : Lists)

def shift := log ((L.d:ℝ)*L.q)
def move (k : C1) : C1 :=
  ⟨(C1.bounded (fun u => k.val (u-L.shift)) (by fun_prop) ‖k.val‖
      (fun u => k.val.norm_coe_le_norm _),
    C1.bounded (fun u => k.slope (u-L.shift)) (by fun_prop) ‖k.slope‖
      (fun u => k.slope.norm_coe_le_norm _)),fun u => by
    simpa using! (k.deriv _).comp u ((hasDerivAt_id' u).sub_const L.shift)⟩

def shortResponse (k : C1) : C1 := (1-L.r)⁻¹ • (k - L.r • L.move k)

lemma short_val (k : C1) (u : ℝ) :
    (L.shortResponse k).val u = (k.val u - L.r*k.val (u-L.shift))/(1-L.r) := by
  rw [div_eq_inv_mul]; rfl

lemma gain_eq :
    L.gain.law = E (1-L.r) • Measure.dirac 1 + E L.r • L.gain.law.map (dilate L.d L.q) := by
  let o : RealLaw := ⟨Measure.dirac 1,inferInstance⟩
  apply (geometric_iff (z := L.gain) (o := o) L.lt).mpr
  rw [gain,Length.distribution L.rp L.lt]
  unfold skipLaw
  congr 1
  funext n
  simp [o]

lemma mean_shift (k : Test) (u : ℝ) :
    (∫ v, k (u+log v) ∂L.gain.law) =
      (1-L.r) * k u + L.r * ∫ v, k (u+log v-L.shift) ∂L.gain.law := by
  let F := fun v => k (u+log v)
  have m : Measurable F := by unfold F; fun_prop
  have d : Measurable (dilate L.d L.q) := by unfold dilate; fun_prop
  have i : Integrable F (Measure.dirac (1:ℝ)) := integrable_dirac (by simp)
  have j : Integrable F (L.gain.law.map (dilate L.d L.q)) :=
    .of_bound m.aestronglyMeasurable ‖k‖ (.of_forall fun _ => k.norm_coe_le_norm _)
  change (∫ v, F v ∂L.gain.law) = _
  conv => lhs; rw [L.gain_eq]
  rw [integral_add_measure (i.smul_measure ENNReal.ofReal_ne_top)
    (j.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (sub_pos.mpr L.lt).le,ENNReal.toReal_ofReal L.rp.le,
    smul_eq_mul,smul_eq_mul,integral_dirac,integral_map d.aemeasurable m.aestronglyMeasurable]
  have e : F 1 = k u := by simp [F]
  rw [e]
  congr 2
  refine integral_congr_ae (L.gain_pos.mono fun v p => ?_)
  simp [F,dilate,shift,Real.log_div p.ne' (mul_pos L.dp L.hq).ne',← add_sub_assoc]

theorem restore (k : C1) (u : ℝ) :
    (∫ v, (L.shortResponse k).val (u+log v) ∂L.gain.law) = k.val u := by
  have h (x : ℝ) : Integrable (fun v => k.val (u+log v-x)) L.gain.law :=
    .of_bound (by fun_prop) ‖k.val‖ (.of_forall fun _ => k.val.norm_coe_le_norm _)
  have i : Integrable (fun v => k.val (u+log v)) L.gain.law := by simpa using h 0
  simp_rw [L.short_val]
  rw [integral_div,integral_sub i ((h _).const_mul _),integral_const_mul,L.mean_shift,
    add_sub_cancel_right,mul_div_cancel_left₀ _ (sub_pos.mpr L.lt).ne']

end SparseLaw.Slope.LogInsert.Lists
