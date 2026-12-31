module

public import SparseLaw.Slope.SplitResponse
public import SparseLaw.Slope.CubicLipschitz

@[expose] public section


/-! # Lifting a shortened test to the original equation

Average translations at the new price, independently of the next
branching step. Translation has coefficient one and no derivative
loss. The first trial recovers the prescribed test.
-/
open MeasureTheory Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
variable (L : Lists)

def translation : Branch ℝ where
  law := L.gain.law
  finite := inferInstance
  next u v := u+log v
  c _ _ := 1
  dc _ _ := 0
  mn u := measurable_const.add measurable_log
  mc _ := measurable_const
  md _ := measurable_const
  regular := .of_forall fun v => ⟨continuous_const,fun u =>
    ⟨(hasDerivAt_id' u).add_const (log v),hasDerivAt_const _ _,by simp,by simp⟩⟩

def expand (f : C1) : C1 := L.translation.operator f

lemma expand_val (f : C1) (u : ℝ) :
    (L.expand f).val u = ∫ v, f.val (u+log v) ∂L.gain.law := by
  change L.translation.L f.val u = _
  simp only [Branch.L,Branch.term,translation,one_mul]

lemma expand_bound (f : C1) : ‖(L.expand f).val‖ ≤ ‖f.val‖ := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro u
  rw [L.expand_val]
  exact (norm_integral_le_of_norm_le_const (C := ‖f.val‖)
    (.of_forall fun _ => f.val.norm_coe_le_norm _)).trans_eq (by simp)

lemma first_trial (f : C1) (u : ℝ) :
    (L.expand f).val u = (1-L.r)*f.val u + L.r*(L.expand f).val (u-L.shift) := by
  rw [L.expand_val,L.expand_val,L.mean_shift]
  simp only [add_sub_right_comm u _ L.shift]

theorem shorten_expand (f : C1) : L.shortResponse (L.expand f) = f := by
  apply C1.ext
  intro u
  rw [L.short_val,L.first_trial f u,add_sub_cancel_right,
    mul_div_cancel_left₀ _ (sub_pos.mpr L.lt).ne']

end SparseLaw.Slope.LogInsert.Lists
