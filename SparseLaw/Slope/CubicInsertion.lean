module

public import SparseLaw.Slope.CubicBilinear

@[expose] public section


/-! # The three positions distinguished by one critical insertion

The opposite output on the sum branch has weight zero. The other
three log outputs are precisely the symmetric form at the given
length. Subtract the same three tests with the inserted mark set to one.
-/
open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert

namespace Skipped
variable (P : Skipped) (k : Test)

def group (u : ℝ) (z : Residual) := anti k (P.x u z) + anti k (P.y u z)

def centred (u : ℝ) (z : Residual) := P.group k u z - P.group k 0 z

lemma group_meas (u : ℝ) : Measurable (P.group k u) := by
  have sx : Measurable (P.x u) := by unfold x A Q V; fun_prop
  have sy : Measurable (P.y u) := by unfold y B Q V; fun_prop
  exact ((anti_cont k).measurable.comp sx).add ((anti_cont k).measurable.comp sy)

lemma centred_meas (u : ℝ) : Measurable (P.centred k u) :=
  (P.group_meas k u).sub (P.group_meas k 0)

theorem insertion (f : C1) (u : ℝ) :
    Integrable (P.centred f.val u) P.μ ∧
    anti (P.branch.operator f).val u = ∫ z, P.centred f.val u z ∂P.μ := by
  let F := fun z => anti f.val (P.branch.next u z) - anti f.val (P.branch.next 0 z)
  have m : Measurable F := ((anti_cont _).measurable.comp (P.branch.mn _)).sub
    ((anti_cont _).measurable.comp (P.branch.mn _))
  have i : Integrable F P.both := by
    refine .of_bound m.aestronglyMeasurable (‖f.val‖*|u|) ?_
    filter_upwards [P.branch.next_dist u 0] with z h
    rw [sub_zero] at h
    exact (diff_bound (K := ‖f.val‖₊) (anti_deriv f.val) f.val.norm_coe_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  have e : P.centred f.val u = fun z => F (tag true z) + F (tag false z) := by
    funext z
    simp only [centred,group,F,branch,next,tag,Bool.false_eq_true,↓reduceIte]
    ring
  rw [e]
  obtain ⟨l,r⟩ := integrable_add_measure.mp i
  exact ⟨((integrable_map_measure m.aestronglyMeasurable (mt true).aemeasurable).mp l).add
    ((integrable_map_measure m.aestronglyMeasurable (mt false).aemeasurable).mp r),
    (P.branch.primitive f u).symm.trans (P.split m i)⟩

end Skipped

namespace Cubic
open Slightly
variable (a : ℝ) (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] (k : Test)

def forms (X Y : ℝ≥0∞) (s : ℝ) :=
  (data a ν).group k (lg X) (left a (Y,s)) + (data a ν).group k (lg X) (right a (Y,s))

lemma positions {X Y : ℝ≥0∞} (x : Live X) (y : Live Y) (s : ℝ) :
    forms a ν k X Y s = anti k (lg (grow a s*(X+Y))) +
      anti k (lg (grow a s*har X Y)) + anti k (lg (grow a s*har Y X)) := by
  have g : (grow a s).toReal = exp (a/3*s) := ENNReal.toReal_ofReal (exp_pos _).le
  simp only [forms,Skipped.group,Skipped.x,Skipped.y,data,left,right,A,B,Q,V,lg,
    exp_log (ENNReal.toReal_pos x.1 x.2),ENNReal.toReal_mul,g,ENNReal.toReal_add x.2 y.2,
    har_real x.1 x.2 y.2,har_real y.1 y.2 x.2,one_mul,zero_mul,mul_zero,
    zero_add,add_zero,div_one,log_zero,anti_zero,add_comm Y.toReal X.toReal,
    mul_comm Y.toReal X.toReal,add_assoc]

lemma forms_mean {X Y : ℝ≥0∞} (x : Live X) (y : Live Y) :
    Integrable (forms a ν k X Y) expo ∧
    2/3 * (∫ s, forms a ν k X Y s ∂expo) = 2*sym a k (X,Y) := by
  have i := length_int a k (X+Y)
  have j := length_int a k (har X Y)
  have l := length_int a k (har Y X)
  rw [show forms a ν k X Y = _ from funext (positions a ν k x y)]
  refine ⟨(i.add j).add l,?_⟩
  have v : Integrable (fun s => anti k (lg (grow a s*(X+Y))) +
      anti k (lg (grow a s*har X Y))) expo := i.add j
  rw [integral_add v l,integral_add i j]
  simp only [sym,grown]
  ring

end Cubic
end SparseLaw.Slope.LogInsert
