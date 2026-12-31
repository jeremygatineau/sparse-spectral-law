module

public import SparseLaw.Slope.GeometricTests

@[expose] public section


/-! # The same segment point for both Poisson lists

Adjoin the common zero atom before blending or after blending.
Thinning gives the same two sums. Split off the empty residual pair
at each segment point, then integrate the resulting signed identity.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw LogInsert Stationary
local notation "E" => ENNReal.ofReal

theorem Split.blend {s : ℝ} {a c y z : RealLaw} (h : Split s a y) (j : Split s c z)
    (t : UnitSeg) : Split s (LogInsert.blend a c t) (LogInsert.blend y z t) := by
  refine ⟨h.pos,h.le,blend_pos h.active j.active t,?_⟩
  have b : E (1-t) + E t = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr t.2.2) t.2.1,sub_add_cancel,ENNReal.ofReal_one]
  simp only [LogInsert.blend,h.law,j.law,smul_add]
  rw [add_add_add_comm,← add_smul,b,one_smul,smul_comm (E (1-t)),smul_comm (E t)]

namespace SegmentInput
variable (S : SegmentInput) {a c : RealLaw} (ha : ∀ᵐ x ∂a.law, 0 ≤ x)
  (hc : ∀ᵐ x ∂c.law, 0 ≤ x)

def full := (base S.hd S.p).avg ha hc S.p S.p.2.1 S.ρ

lemma pair_blend (h : Split S.lists.s a S.a) (j : Split S.lists.s c S.b) (t : UnitSeg) :
    pairs S.d a c t = (S.lists.atPoint S.hb t).pair := by
  change (mixture S.d 0 (blend a c t)).law.prod (mixture S.d 0 (blend a c t)).law = _
  rw [(h.blend j t).thin]
  rfl

lemma integrate_test (k : C1) (u : ℝ) (b : ℝ) :
    ((S.full ha hc).operator k).val u - b =
      ∫ t, (∫ z, S.d*S.lists.raw k.val u z ∂pairs S.d a c t)-b ∂S.ρ := by
  let F := fun z => S.d*S.lists.raw k.val u z
  have i : Integrable F ((pairs S.d a c ∘ₖ Kernel.const Unit S.ρ) ()) :=
    (S.full ha hc).int_test k.val (exp_pos u)
  have j : Integrable (fun t => ∫ z, F z ∂pairs S.d a c t) S.ρ := i.integral_comp
  rw [integral_sub j (integrable_const _),integral_const,probReal_univ,one_smul]
  exact congrArg (· - b) (Kernel.integral_comp i)

theorem segment_action (h : Split S.lists.s a S.a) (j : Split S.lists.s c S.b)
    (k : C1) (u : ℝ) :
    ((S.full ha hc).operator k).val u - S.lists.r*k.val (u-S.lists.shift) =
      (1-S.lists.r)*S.operator.L (S.lists.shortResponse k).val u := by
  rw [S.integrate_test ha hc,operator,Lists.signed_average,← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  dsimp only
  rw [S.pair_blend h j t]
  exact sub_eq_of_eq_add' ((S.lists.atPoint S.hb t).action k u)

theorem conjugate (h : Split S.lists.s a S.a) (j : Split S.lists.s c S.b)
    (f : C1) :
    (S.full ha hc).system 1 (S.lists.expand f) =
      (1-S.lists.r) • S.operator.system 1 f := by
  apply C1.ext
  intro u
  have e := S.segment_action ha hc h j (S.lists.expand f) u
  rw [S.lists.shorten_expand] at e
  rw [Probe.system_val]
  change _ = (1-S.lists.r)*(S.operator.system 1 f).val u
  rw [Branch.system_val]
  linarith only [e,S.lists.first_trial f u]

end SegmentInput
end SparseLaw.Slope.Survival
