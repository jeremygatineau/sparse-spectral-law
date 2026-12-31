module

public import SparseLaw.Slope.JetKernel
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The signed log operator on bounded C¹ tests -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert
namespace C1

theorem ext {f g : C1} (h : ∀ x, f.val x = g.val x) : f = g := by
  have e : f.val = g.val := BoundedContinuousFunction.ext h
  refine Subtype.ext (Prod.ext e (show f.slope = g.slope from ?_))
  ext x
  have u := f.deriv x
  rw [e] at u
  exact u.unique (g.deriv x)

def bounded (f : ℝ → ℝ) (c : Continuous f) (M : ℝ) (h : ∀ x, ‖f x‖ ≤ M) : Test :=
  BoundedContinuousFunction.mkOfBound ⟨f,c⟩ (M+M) fun x y =>
    (dist_le_norm_add_norm _ _).trans (add_le_add (h x) (h y))

end C1

namespace Probe
variable {base : Base} (b : Probe base) {z : ℝ × ℝ} {t : ℝ}

lemma mx (t : ℝ) : Measurable (b.x t) := (b.mp t).fst.log
lemma my (t : ℝ) : Measurable (b.y t) := (b.mm t).fst.log
lemma mc (t : ℝ) : Measurable (b.c t) := by unfold c same Q V; fun_prop
lemma mr' (t : ℝ) : Measurable (b.r t) := by unfold r cross Q V; fun_prop

lemma mtest (f : Test) (t : ℝ) : Measurable (b.test f t) :=
  measurable_const.mul (((b.mc t).mul (f.continuous.measurable.comp (b.mx t))).sub
    ((b.mr' t).mul (f.continuous.measurable.comp (b.my t))))

lemma mdx (f : C1) (t : ℝ) : Measurable (b.dx f t) := by
  have x := b.mx t
  have y := b.my t
  have i := b.mc t
  have j := b.mr' t
  unfold dx
  fun_prop

lemma dx_cont (f : C1) (hz : 0 ≤ z.1 ∧ 0 ≤ z.2) :
    Continuous (fun u => b.dx f (exp u) z) := by
  obtain ⟨i,j⟩ := hz
  have hd := b.dp
  have hq := b.hq
  have x : Continuous (fun u => b.x (exp u) z) := by
    unfold x plus A Q V; dsimp; fun_prop (disch := first | positivity | intro u; positivity)
  have y : Continuous (fun u => b.y (exp u) z) := by
    rcases j.eq_or_lt with e|p
    · simp only [Probe.y,minus,B,← e,zero_div]; exact continuous_const
    unfold Probe.y minus B Q V; dsimp; fun_prop (disch := first | positivity | intro u; positivity)
  have l : Continuous (fun u => b.c (exp u) z) := by unfold c same Q V; fun_prop (disch := first | positivity | intro u; positivity)
  have r : Continuous (fun u => b.r (exp u) z) := by unfold Probe.r cross Q V; fun_prop (disch := first | positivity | intro u; positivity)
  unfold dx
  fun_prop

lemma int_test (f : Test) (ht : 0 < t) : Integrable (b.test f t) b.pair :=
  .of_bound (b.mtest f t).aestronglyMeasurable _ (b.nn.mono fun _ h => b.test_bound f ht h)

lemma int_dx (f : C1) (ht : 0 < t) : Integrable (b.dx f t) b.pair :=
  .of_bound (b.mdx f t).aestronglyMeasurable _ (b.nn.mono fun _ h => b.dx_norm f ht h)

def L (f : Test) (t : ℝ) := ∫ z, b.test f t z ∂b.pair
lemma L_eq (f : Test) (t : ℝ) : b.L f t = ∫ z, b.test f t z ∂b.pair := rfl

theorem L_deriv (f : C1) (u : ℝ) :
    HasDerivAt (fun v => b.L f.val (exp v)) (∫ z, b.dx f (exp u) z ∂b.pair) u := by
  simp_rw [L_eq]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v => b.test f.val (exp v)) (F' := fun v => b.dx f (exp v))
    (s := univ) (x₀ := u) (bound := fun _ => 2*b.d*‖f‖) univ_mem
    (.of_forall fun _ => (b.mtest _ _).aestronglyMeasurable) (b.int_test _ (exp_pos u))
    (b.mdx _ _).aestronglyMeasurable (b.nn.mono fun _ h v _ => b.dx_norm f (exp_pos v) h)
    (integrable_const _) (b.nn.mono fun _ h v _ => b.test_deriv f v h)).2

lemma dx_mean_cont (f : C1) :
    Continuous (fun u => ∫ z, b.dx f (exp u) z ∂b.pair) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => 2*b.d*‖f‖)
    (.of_forall fun v => (b.mdx f _).aestronglyMeasurable)
    (.of_forall fun v => b.nn.mono fun _ h => b.dx_norm f (exp_pos v) h)
    (integrable_const _) (b.nn.mono fun _ h => (b.dx_cont f h).continuousAt.tendsto)

lemma L_bound (f : C1) (u : ℝ) : ‖b.L f.val (exp u)‖ ≤ 2*b.d*‖f‖ := by
  rw [b.L_eq]
  have i := b.int_test f.val (exp_pos u)
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae i.norm
    (integrable_const ((b.d:ℝ)*‖f.val‖)) (b.nn.mono fun _ h => b.test_bound _ (exp_pos u) h)).trans ?_)
  simp only [integral_const,probReal_univ,one_smul]
  linarith [mul_le_mul_of_nonneg_left f.val_le b.dp.le, mul_nonneg b.dp.le (norm_nonneg f)]

lemma dx_mean_bound (f : C1) (u : ℝ) : ‖∫ z, b.dx f (exp u) z ∂b.pair‖ ≤ 2*b.d*‖f‖ := by
  have i := b.int_dx f (exp_pos u)
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae i.norm
    (integrable_const (2*b.d*‖f‖)) (b.nn.mono fun _ h => b.dx_norm f (exp_pos u) h)).trans_eq ?_)
  simp

def applyL (f : C1) : C1 :=
  ⟨(C1.bounded _ (continuous_iff_continuousAt.mpr fun u => (b.L_deriv f u).continuousAt)
      _ (b.L_bound f),C1.bounded _ (b.dx_mean_cont f) _ (b.dx_mean_bound f)),b.L_deriv f⟩

lemma applyL_val (f : C1) (x : ℝ) : (b.applyL f).val x = b.L f.val (exp x) := rfl

set_option backward.isDefEq.respectTransparency false in
def operator : C1 →L[ℝ] C1 := by
  let T : C1 →ₗ[ℝ] C1 :=
    { toFun := b.applyL
      map_add' := by
        intro f g
        apply C1.ext
        intro u
        change b.L (f.val+g.val) (exp u) =
          b.L f.val (exp u)+b.L g.val (exp u)
        simp_rw [L_eq]
        rw [← integral_add (b.int_test f.val (exp_pos u)) (b.int_test g.val (exp_pos u))]
        refine integral_congr_ae (.of_forall fun z => ?_)
        simp [test]
        ring
      map_smul' := by
        intro s f
        apply C1.ext
        intro u
        change b.L (s • f.val) (exp u) = s*b.L f.val (exp u)
        simp_rw [L_eq]
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun z => ?_)
        simp [test]
        ring }
  have bound (f : C1) : ‖T f‖ ≤ 2*b.d*‖f‖ := by
    change max ‖(b.applyL f).val‖ ‖(b.applyL f).slope‖ ≤ _
    exact max_le (BoundedContinuousFunction.norm_le_of_nonempty.mpr (b.L_bound f))
      (BoundedContinuousFunction.norm_le_of_nonempty.mpr (b.dx_mean_bound f))
  exact LinearMap.mkContinuous (E := C1) (F := C1) (σ := RingHom.id ℝ) T (2*b.d) bound

lemma operator_val (f : C1) (x : ℝ) : (b.operator f).val x = b.L f.val (exp x) := rfl
lemma operator_slope (f : C1) (x : ℝ) :
    (b.operator f).slope x = ∫ z, b.dx f (exp x) z ∂b.pair := rfl

end Probe
end SparseLaw.Slope.LogInsert
