module

public import SparseLaw.Slope.CubicNearby

@[expose] public section


/-! # The forcing after removing pure dilations

For the rescaling (1−r) f = k − rSk the term with both counts zero
vanishes. The normalized right hand side is −2 times the residual
integral of bq/Q. It is bounded in C¹ by twice the residual mass.
-/
open MeasureTheory Set Filter Topology Real
noncomputable section
namespace SparseLaw.Slope.LogInsert.Skipped
variable (P : Skipped)

def diag (u : ℝ) (z : Residual) := P.q / Q P.d P.q 1 z.1.1 z.1.2 (exp u)
def load (u : ℝ) (z : Residual) := -2 * (P.b u z * P.diag u z)
def changeLoad (u : ℝ) (z : Residual) := P.load u z * (1-2*P.b u z)

lemma ml (u : ℝ) : Measurable (P.load u) := by unfold load diag b cross Q V; fun_prop
lemma mdl (u : ℝ) : Measurable (P.changeLoad u) := by unfold changeLoad load diag b cross Q V; fun_prop

lemma diag_le (u : ℝ) {z : Residual} (a : 0 ≤ z.1.1) (j : 0 ≤ z.1.2) :
    P.diag u z ∈ Icc (0:ℝ) 1 := by
  have p := P.dp
  have q := P.qp
  unfold diag Q V
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))⟩

lemma load_le (u : ℝ) {z : Residual} (a : 0 ≤ z.1.1) (j : 0 ≤ z.1.2) :
    |P.load u z| ≤ 2 := by
  obtain ⟨c,h,m⟩ := P.range u a j
  obtain ⟨s,t⟩ := P.diag_le u a j
  rw [load,abs_mul,abs_neg,abs_of_pos two_pos,abs_of_nonneg (mul_nonneg h s)]
  exact mul_le_of_le_one_right two_pos.le ((mul_le_of_le_one_right h t).trans (by linarith))

lemma change_le (u : ℝ) {z : Residual} (a : 0 ≤ z.1.1) (j : 0 ≤ z.1.2) :
    |P.changeLoad u z| ≤ 2 := by
  obtain ⟨c,h,m⟩ := P.range u a j
  rw [changeLoad,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (abs_le.mpr ⟨by linarith,by linarith⟩)).trans (P.load_le _ a j)

lemma load_deriv (u : ℝ) {z : Residual} (a : 0 ≤ z.1.1) (j : 0 ≤ z.1.2) :
    HasDerivAt (fun v => P.load v z) (P.changeLoad u z) u := by
  have b' := (coefficient_derivatives P.dp P.qp a j u).2
  have d' := (log_derivatives P.dp P.qp zero_le_one a j u one_pos).2.2
  refine ((b'.mul d').const_mul (-2)).congr_deriv ?_
  unfold changeLoad load diag b
  ring

lemma load_int (u : ℝ) : Integrable (P.load u) P.μ :=
  .of_bound (P.ml u).aestronglyMeasurable 2
    (P.valid.mono fun _ h => P.load_le _ h.1 h.2.1)

lemma mean_deriv (u : ℝ) :
    HasDerivAt (fun v => ∫ z, P.load v z ∂P.μ) (∫ z, P.changeLoad u z ∂P.μ) u :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := P.load) (F' := P.changeLoad) (s := univ) (x₀ := u)
    (bound := fun _ => 2) univ_mem
    (.of_forall fun _ => (P.ml _).aestronglyMeasurable) (P.load_int _)
    (P.mdl _).aestronglyMeasurable (P.valid.mono fun _ h v _ => P.change_le v h.1 h.2.1)
    (integrable_const _) (P.valid.mono fun _ h v _ => P.load_deriv v h.1 h.2.1)).2

lemma mean_cont : Continuous (fun v => ∫ z, P.changeLoad v z ∂P.μ) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2)
    (.of_forall fun _ => (P.mdl _).aestronglyMeasurable)
    (.of_forall fun v => P.valid.mono fun _ h => P.change_le v h.1 h.2.1)
    (integrable_const _) ?_
  filter_upwards [P.valid] with z h
  have a := (P.load_deriv u h.1 h.2.1).continuousAt
  have j : ContinuousAt (fun v => P.b v z) u :=
    (coefficient_derivatives P.dp P.qp h.1 h.2.1 u).2.continuousAt
  exact (a.mul (continuousAt_const.sub (continuousAt_const.mul j))).tendsto

lemma load_bound (u : ℝ) : ‖∫ z, P.load u z ∂P.μ‖ ≤ 2*P.μ.real univ :=
  (norm_integral_le_of_norm_le_const (C := 2)
    (P.valid.mono fun _ h => P.load_le u h.1 h.2.1)).trans_eq (by ring)

lemma change_bound (u : ℝ) : ‖∫ z, P.changeLoad u z ∂P.μ‖ ≤ 2*P.μ.real univ :=
  (norm_integral_le_of_norm_le_const (C := 2)
    (P.valid.mono fun _ h => P.change_le u h.1 h.2.1)).trans_eq (by ring)

def forcing : C1 :=
  ⟨(C1.bounded _ (continuous_iff_continuousAt.mpr fun u => (P.mean_deriv u).continuousAt)
      _ P.load_bound,C1.bounded _ P.mean_cont _ P.change_bound),P.mean_deriv⟩

lemma forcing_val (u : ℝ) : P.forcing.val u = ∫ z, P.load u z ∂P.μ := rfl
lemma forcing_bound : ‖P.forcing‖ ≤ 2*P.μ.real univ :=
  max_le (BoundedContinuousFunction.norm_le_of_nonempty.mpr P.load_bound)
    (BoundedContinuousFunction.norm_le_of_nonempty.mpr P.change_bound)

end SparseLaw.Slope.LogInsert.Skipped
