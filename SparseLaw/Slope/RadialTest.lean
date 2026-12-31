module

public import SparseLaw.Slope.LiveLaw

@[expose] public section


/-! # The forcing term for the radial observable

Adding a mark on either side gives the same integral by symmetry.
Its derivative in the inserted log mark is −2d b p/Q. The same
constant bounds it and its derivative, regardless of the input law.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Probe
variable {b : Base} (P : Probe b) {z : ℝ × ℝ} {t : ℝ}

def diag (t : ℝ) (z : ℝ × ℝ) := P.q/Q P.d P.q 1 z.1 z.2 t
def load (t : ℝ) (z : ℝ × ℝ) := -(2*(P.d:ℝ))*(P.r t z*P.diag t z)
def dload (t : ℝ) (z : ℝ × ℝ) := P.load t z*(1-2*P.r t z)
def D (u : ℝ) := 2*P.d * ∫ z, P.diag (exp u) z ∂P.pair
def G (u : ℝ) := ∫ z, P.load (exp u) z ∂P.pair
def G' (u : ℝ) := ∫ z, P.dload (exp u) z ∂P.pair

lemma mdiag (t : ℝ) : Measurable (P.diag t) := by unfold diag Q V; fun_prop
lemma mload (t : ℝ) : Measurable (P.load t) := measurable_const.mul ((P.mr' _).mul (P.mdiag _))
lemma mdload (t : ℝ) : Measurable (P.dload t) :=
  (P.mload _).mul (measurable_const.sub (measurable_const.mul (P.mr' _)))

lemma diag_range (ht : 0 < t) (h : 0 ≤ z.1 ∧ 0 ≤ z.2) : P.diag t z ∈ Icc (0:ℝ) 1 := by
  have d := P.dp
  have p := P.hq
  obtain ⟨i,j⟩ := h
  unfold diag Q V
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))⟩

lemma load_bound (ht : 0 < t) (h : 0 ≤ z.1 ∧ 0 ≤ z.2) : ‖P.load t z‖ ≤ 2*P.d := by
  obtain ⟨i,j,l⟩ := P.weight ht h
  obtain ⟨m,n⟩ := P.diag_range ht h
  rw [Real.norm_eq_abs,load,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*(P.d:ℝ)),
    abs_of_nonneg (mul_nonneg j m)]
  exact mul_le_of_le_one_right (by positivity) ((mul_le_of_le_one_right j n).trans (by linarith))

lemma dload_bound (ht : 0 < t) (h : 0 ≤ z.1 ∧ 0 ≤ z.2) : ‖P.dload t z‖ ≤ 2*P.d := by
  obtain ⟨i,j,l⟩ := P.weight ht h
  rw [dload,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩ :
    |1-2*P.r t z| ≤ 1)).trans (P.load_bound ht h)

lemma diag_int (ht : 0 < t) : Integrable (P.diag t) P.pair :=
  .of_bound (P.mdiag t).aestronglyMeasurable 1 (P.nn.mono fun _ h =>
    (Real.norm_of_nonneg (P.diag_range ht h).1).trans_le (P.diag_range ht h).2)

lemma load_int (ht : 0 < t) : Integrable (P.load t) P.pair :=
  .of_bound (P.mload t).aestronglyMeasurable _ (P.nn.mono fun _ => P.load_bound ht)

lemma diag_deriv (u : ℝ) (h : 0 ≤ z.1 ∧ 0 ≤ z.2) :
    HasDerivAt (fun v => 2*P.d*P.diag (exp v) z) (P.load (exp u) z) u := by
  refine ((log_derivatives P.dp P.hq zero_le_one h.1 h.2 u one_pos).2.2.const_mul
    (2*(P.d:ℝ))).congr_deriv ?_
  unfold load diag r
  ring

lemma load_deriv (u : ℝ) (h : 0 ≤ z.1 ∧ 0 ≤ z.2) :
    HasDerivAt (fun v => P.load (exp v) z) (P.dload (exp u) z) u := by
  have j := (log_derivatives P.dp P.hq zero_le_one h.1 h.2 u one_pos).2.2
  have l := (coefficient_derivatives P.dp P.hq h.1 h.2 u).2
  refine ((l.mul j).const_mul (-(2*(P.d:ℝ)))).congr_deriv ?_
  unfold dload load diag r
  ring

lemma D_deriv (u : ℝ) : HasDerivAt P.D (P.G u) u := by
  have e : P.D = fun x => ∫ z, 2*P.d*P.diag (exp x) z ∂P.pair :=
    funext fun _ => (integral_const_mul _ _).symm
  rw [e]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v z => 2*P.d*P.diag (exp v) z) (F' := fun v => P.load (exp v))
    (s := univ) (x₀ := u) (bound := fun _ => 2*(P.d:ℝ)) univ_mem
    (.of_forall fun _ => (measurable_const.mul (P.mdiag _)).aestronglyMeasurable)
    ((P.diag_int (exp_pos _)).const_mul _) (P.mload _).aestronglyMeasurable
    (P.nn.mono fun _ h v _ => P.load_bound (exp_pos v) h)
    (integrable_const _) (P.nn.mono fun _ h v _ => P.diag_deriv v h)).2

lemma G_deriv (u : ℝ) : HasDerivAt P.G (P.G' u) u :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v => P.load (exp v)) (F' := fun v => P.dload (exp v))
    (s := univ) (x₀ := u) (bound := fun _ => 2*(P.d:ℝ)) univ_mem
    (.of_forall fun _ => (P.mload _).aestronglyMeasurable) (P.load_int (exp_pos _))
    (P.mdload _).aestronglyMeasurable (P.nn.mono fun _ h v _ => P.dload_bound (exp_pos v) h)
    (integrable_const _) (P.nn.mono fun _ h v _ => P.load_deriv v h)).2

lemma G'_cont : Continuous P.G' := by
  apply continuous_iff_continuousAt.mpr
  intro u
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2*(P.d:ℝ))
    (.of_forall fun _ => (P.mdload _).aestronglyMeasurable)
    (.of_forall fun v => P.nn.mono fun _ h => P.dload_bound (exp_pos v) h)
    (integrable_const _) ?_
  filter_upwards [P.nn] with z h
  have j := (P.load_deriv u h).continuousAt
  have l := (coefficient_derivatives P.dp P.hq h.1 h.2 u).2.continuousAt
  exact (j.mul (continuousAt_const.sub (continuousAt_const.mul l))).tendsto

lemma G_bound (u : ℝ) : ‖P.G u‖ ≤ 2*P.d :=
  (norm_integral_le_of_norm_le_const (P.nn.mono fun _ h =>
    P.load_bound (exp_pos u) h)).trans_eq (by simp)
lemma G'_bound (u : ℝ) : ‖P.G' u‖ ≤ 2*P.d :=
  (norm_integral_le_of_norm_le_const (P.nn.mono fun _ h =>
    P.dload_bound (exp_pos u) h)).trans_eq (by simp)

def forcing : C1 :=
  ⟨(C1.bounded _ (continuous_iff_continuousAt.mpr fun u => (P.G_deriv u).continuousAt) _ P.G_bound,
    C1.bounded _ P.G'_cont _ P.G'_bound),P.G_deriv⟩

lemma forcing_bound : ‖P.forcing‖ ≤ 2*P.d :=
  max_le (BoundedContinuousFunction.norm_le_of_nonempty.mpr P.G_bound)
    (BoundedContinuousFunction.norm_le_of_nonempty.mpr P.G'_bound)

lemma forcing_anti (x : ℝ) : anti P.forcing.val x = P.D x - P.D 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => P.D_deriv y)
    (P.forcing.val.continuous.intervalIntegrable _ _)

end SparseLaw.Slope.LogInsert.Probe
