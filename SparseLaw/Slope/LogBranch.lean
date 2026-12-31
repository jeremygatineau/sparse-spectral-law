module

public import SparseLaw.Slope.LogOperator

@[expose] public section


/-! # One branch of the shortened insertion operator

Give each residual pair both signs, with the original finite mass on
each copy. On the log line the signed coefficient is exactly the
derivative of the next state, including when the opposite weight is zero.
This formulation lets the independent length vary with the sample.
-/
open MeasureTheory Set Filter Topology Real
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert

structure Branch (Ω : Type) [MeasurableSpace Ω] where
  law : Measure Ω
  finite : IsFiniteMeasure law
  next : ℝ → Ω → ℝ
  c : ℝ → Ω → ℝ
  dc : ℝ → Ω → ℝ
  mn : ∀ u, Measurable (next u)
  mc : ∀ u, Measurable (c u)
  md : ∀ u, Measurable (dc u)
  regular : ∀ᵐ z ∂law, Continuous (fun u => dc u z) ∧ ∀ u,
    HasDerivAt (fun v => next v z) (c u z) u ∧
    HasDerivAt (fun v => c v z) (dc u z) u ∧ |c u z| ≤ 1 ∧ |dc u z| ≤ 1

attribute [instance] Branch.finite
namespace Branch
variable {Ω : Type} [MeasurableSpace Ω] (P : Branch Ω)

def mass := P.law.real univ
def term (f : Test) (u : ℝ) (z : Ω) := P.c u z * f (P.next u z)
def jet (f : C1) (u : ℝ) (z : Ω) :=
  P.dc u z * f.val (P.next u z) + P.c u z ^ 2 * f.slope (P.next u z)
def L (f : Test) (u : ℝ) := ∫ z, P.term f u z ∂P.law
def K (f : ℝ → ℝ) (u : ℝ) := ∫ z, |P.c u z| * f (P.next u z) ∂P.law
def J (f : ℝ → ℝ) (u : ℝ) := ∫ z, P.c u z ^ 2 * f (P.next u z) ∂P.law

lemma mt (f : Test) (u : ℝ) : Measurable (P.term f u) :=
  (P.mc u).mul (f.continuous.measurable.comp (P.mn u))
lemma mj (f : C1) (u : ℝ) : Measurable (P.jet f u) :=
  ((P.md u).mul (f.val.continuous.measurable.comp (P.mn u))).add
    (((P.mc u).pow_const 2).mul (f.slope.continuous.measurable.comp (P.mn u)))

lemma bound (f : Test) (u : ℝ) : ∀ᵐ z ∂P.law, ‖P.term f u z‖ ≤ ‖f‖ := by
  filter_upwards [P.regular] with z hz
  rw [Real.norm_eq_abs,term,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hz.2 u).2.2.1).trans (f.norm_coe_le_norm _)

lemma square_le (u : ℝ) : ∀ᵐ z ∂P.law, P.c u z ^ 2 ≤ |P.c u z| := by
  filter_upwards [P.regular] with z hz
  rw [← sq_abs,pow_two]
  exact mul_le_of_le_one_right (abs_nonneg _) (hz.2 u).2.2.1

lemma jet_bound (f : C1) : ∀ᵐ z ∂P.law, ∀ u, ‖P.jet f u z‖ ≤ 2*‖f‖ := by
  filter_upwards [P.regular] with z hz u
  obtain ⟨_,_,a,b⟩ := hz.2 u
  rw [Real.norm_eq_abs,jet,two_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_pow]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) b).trans
    ((f.val.norm_coe_le_norm _).trans f.val_le))
    ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) a)).trans
      ((f.slope.norm_coe_le_norm _).trans f.slope_le))

lemma it (f : Test) (u : ℝ) : Integrable (P.term f u) P.law :=
  .of_bound (P.mt f u).aestronglyMeasurable _ (P.bound f u)
lemma ij (f : C1) (u : ℝ) : Integrable (P.jet f u) P.law :=
  .of_bound (P.mj f u).aestronglyMeasurable _ ((P.jet_bound f).mono fun _ h => h u)

theorem deriv (f : C1) (u : ℝ) :
    HasDerivAt (P.L f.val) (∫ z, P.jet f u z ∂P.law) u := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := P.term f.val) (F' := P.jet f) (s := univ) (x₀ := u)
    (bound := fun _ => 2*‖f‖) univ_mem
    (.of_forall fun v => (P.mt _ _).aestronglyMeasurable) (P.it _ _)
    (P.mj _ _).aestronglyMeasurable ((P.jet_bound f).mono fun _ h v _ => h v)
    (integrable_const _) ?_).2
  filter_upwards [P.regular] with z hz v _
  obtain ⟨n,c,_⟩ := hz.2 v
  refine (c.mul ((f.deriv _).comp v n)).congr_deriv ?_
  simp only [Function.comp_apply,jet]
  ring

lemma jet_cont (f : C1) : Continuous (fun u => ∫ z, P.jet f u z ∂P.law) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2*‖f‖)
    (.of_forall fun v => (P.mj f v).aestronglyMeasurable)
    (.of_forall fun v => (P.jet_bound f).mono fun _ h => h v)
    (integrable_const _) ?_
  filter_upwards [P.regular] with z hz
  have a : Continuous (fun v => P.next v z) :=
    continuous_iff_continuousAt.mpr fun v => (hz.2 v).1.continuousAt
  have b : Continuous (fun v => P.c v z) :=
    continuous_iff_continuousAt.mpr fun v => (hz.2 v).2.1.continuousAt
  exact ((hz.1.mul (f.val.continuous.comp a)).add
    ((b.pow 2).mul (f.slope.continuous.comp a))).continuousAt.tendsto

end Branch
end SparseLaw.Slope.LogInsert
