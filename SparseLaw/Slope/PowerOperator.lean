module

public import SparseLaw.Slope.PowerAction

@[expose] public section


/-! # The coefficient of the leading derivative gains one signed power -/
open MeasureTheory Set Filter Topology Real
noncomputable section
namespace SparseLaw.Slope.LogInsert.Branch
variable {Ω : Type} [MeasurableSpace Ω] {P : Branch Ω} {B : ℝ} {j : ℕ}

namespace Powers
variable (h : P.Powers 1 B) (p : 1 ≤ j)
include h p

lemma lower_int (f : Test) (u : ℝ) :
    Integrable (fun z => P.dPower j u z*f (P.next u z)) P.law := by
  refine .of_bound ((h.md p u).mul
    (f.continuous.measurable.comp (P.mn u)).aestronglyMeasurable) (B*‖f‖) ?_
  filter_upwards [h.jets j p] with z m
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (m.prime.val u) (f.norm_coe_le_norm _) (abs_nonneg _) h.pos

theorem action_deriv (f : C1) (u : ℝ) :
    HasDerivAt (P.T j f.val) (P.lowerTerm j f.val u + P.T (j+1) f.slope u) u := by
  unfold lowerTerm T act
  rw [← integral_add (h.lower_int p f.val u) (P.power_int (j+1) f.slope u)]
  let A (v : ℝ) (z : Ω) := P.power j v z*f.val (P.next v z)
  let D (v : ℝ) (z : Ω) :=
    P.dPower j v z*f.val (P.next v z) + P.power (j+1) v z*f.slope (P.next v z)
  have m (v : ℝ) : AEStronglyMeasurable (D v) P.law :=
    ((h.lower_int p f.val v).add (P.power_int (j+1) f.slope v)).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := A) (F' := D) (s := univ) (x₀ := u) (bound := fun _ => B*‖f.val‖+‖f.slope‖)
    univ_mem (.of_forall fun v => (P.power_int j f.val v).aestronglyMeasurable)
    (P.power_int j f.val u) (m u) ?_ (integrable_const _) ?_).2
  · filter_upwards [h.jets j p,P.regular] with z l a v _
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Real.norm_eq_abs (P.dPower _ _ _),Real.norm_eq_abs (P.power _ _ _),
      power,abs_pow]
    exact add_le_add (mul_le_mul (l.prime.val v) (f.val.norm_coe_le_norm _)
      (norm_nonneg _) h.pos)
      ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) (a.2 v).2.2.1)).trans
        (f.slope.norm_coe_le_norm _))
  filter_upwards [h.jets j p,P.regular] with z l a v _
  refine ((l.diff v).mul ((f.deriv _).comp v (a.2 v).1)).congr_deriv ?_
  simp only [Function.comp_apply,D,dPower,power,pow_succ]
  ring

def applyPower (f : C1) : C1 := (h.leading le_rfl p f.smooth_one).toC1

set_option backward.isDefEq.respectTransparency false in
def operator : C1 →L[ℝ] C1 := by
  let A : C1 →ₗ[ℝ] C1 :=
    { toFun := h.applyPower p
      map_add' := by
        intro f g
        apply C1.ext
        intro u
        change P.T j (f.val+g.val) u = P.T j f.val u + P.T j g.val u
        unfold T act
        rw [← integral_add (P.power_int _ f.val u) (P.power_int _ g.val u)]
        exact integral_congr_ae (.of_forall fun z => by simp [mul_add])
      map_smul' := by
        intro s f
        apply C1.ext
        intro u
        change P.T j (s • f.val) u = s * P.T j f.val u
        unfold T act
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun z => by simp [mul_left_comm]) }
  exact LinearMap.mkContinuous (E := C1) (F := C1) (σ := RingHom.id ℝ) A
    (actionCost 1 B P.mass) fun f => (h.leading le_rfl p f.smooth_one).norm

def system (γ : ℝ) : C1 →L[ℝ] C1 := Probe.along (X := C1) (h.operator p) γ

lemma value (γ : ℝ) (f : C1) (u : ℝ) :
    (h.system p γ f).val u = f.val u - γ*P.T j f.val u := rfl

lemma slope (γ : ℝ) (f : C1) (u : ℝ) :
    (h.system p γ f).slope u = f.slope u -
      γ*(P.lowerTerm j f.val u + P.T (j+1) f.slope u) := by
  change f.slope u - γ*_root_.deriv (P.T j f.val) u = _
  rw [(h.action_deriv p f u).deriv]

end Powers
end SparseLaw.Slope.LogInsert.Branch
