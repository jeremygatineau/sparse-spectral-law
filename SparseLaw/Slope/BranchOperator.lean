module

public import SparseLaw.Slope.LogBranch
public import SparseLaw.Slope.LogBound
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Bounds for the signed operator and its differentiated equation -/
open MeasureTheory Set Filter Topology Real
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Branch
variable {Ω : Type} [MeasurableSpace Ω] (P : Branch Ω)

lemma mass_nn : 0 ≤ P.mass := measureReal_nonneg

lemma estimate {F : Ω → ℝ} (h : Integrable F P.law) {b : ℝ}
    (H : ∀ᵐ z ∂P.law, ‖F z‖ ≤ b) : ‖∫ z, F z ∂P.law‖ ≤ P.mass*b := by
  apply (norm_integral_le_integral_norm _).trans
  simpa [mass,integral_const,smul_eq_mul] using integral_mono_ae h.norm (integrable_const b) H

lemma value_bound (f : C1) (u : ℝ) : ‖P.L f.val u‖ ≤ 2*P.mass*‖f‖ := by
  apply (P.estimate (P.it f.val u) (P.bound f.val u)).trans
  linarith only [mul_le_mul_of_nonneg_left f.val_le P.mass_nn,mul_nonneg P.mass_nn (norm_nonneg f)]

lemma slope_bound (f : C1) (u : ℝ) :
    ‖∫ z, P.jet f u z ∂P.law‖ ≤ 2*P.mass*‖f‖ := by
  exact (P.estimate (P.ij f u) ((P.jet_bound f).mono fun _ h => h u)).trans_eq (by ring)

def applyL (f : C1) : C1 :=
  ⟨(C1.bounded _ (continuous_iff_continuousAt.mpr fun u => (P.deriv f u).continuousAt)
      _ (P.value_bound f),C1.bounded _ (P.jet_cont f) _ (P.slope_bound f)),P.deriv f⟩

set_option backward.isDefEq.respectTransparency false in
def operator : C1 →L[ℝ] C1 := by
  let T : C1 →ₗ[ℝ] C1 :=
    { toFun := P.applyL
      map_add' := by
        intro f g
        apply C1.ext
        intro u
        change P.L (f.val+g.val) u = P.L f.val u + P.L g.val u
        unfold L
        rw [← integral_add (P.it f.val u) (P.it g.val u)]
        exact integral_congr_ae (.of_forall fun z => by simp [term,mul_add])
      map_smul' := by
        intro s f
        apply C1.ext
        intro u
        change P.L (s • f.val) u = s * P.L f.val u
        unfold L
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun z => by simp [term,mul_left_comm]) }
  have bound (f : C1) : ‖T f‖ ≤ 2*P.mass*‖f‖ := by
    change max ‖(P.applyL f).val‖ ‖(P.applyL f).slope‖ ≤ _
    exact max_le (BoundedContinuousFunction.norm_le_of_nonempty.mpr (P.value_bound f))
      (BoundedContinuousFunction.norm_le_of_nonempty.mpr (P.slope_bound f))
  exact LinearMap.mkContinuous (E := C1) (F := C1) (σ := RingHom.id ℝ) T (2*P.mass) bound

def system (γ : ℝ) : C1 →L[ℝ] C1 := Probe.along (X := C1) P.operator γ
lemma system_val (f : C1) (γ u : ℝ) :
    (P.system γ f).val u = f.val u - γ * P.L f.val u := rfl
lemma system_slope (f : C1) (γ u : ℝ) :
    (P.system γ f).slope u = f.slope u - γ * ∫ z, P.jet f u z ∂P.law := rfl

lemma J_int (w : Test) (u : ℝ) :
    Integrable (fun z => P.c u z ^ 2 * w (P.next u z)) P.law := by
  refine .of_bound (((P.mc u).pow_const 2).mul
    (w.continuous.measurable.comp (P.mn u))).aestronglyMeasurable ‖w‖ ?_
  filter_upwards [P.regular] with z h
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (h.2 u).2.2.1)).trans
    (w.norm_coe_le_norm _)

lemma K_int (w : Test) (u : ℝ) :
    Integrable (fun z => |P.c u z| * w (P.next u z)) P.law := by
  refine .of_bound ((continuous_abs.measurable.comp (P.mc u)).mul
    (w.continuous.measurable.comp (P.mn u))).aestronglyMeasurable ‖w‖ ?_
  filter_upwards [P.regular] with z h
  rw [Real.norm_eq_abs,abs_mul,abs_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (h.2 u).2.2.1).trans (w.norm_coe_le_norm _)

lemma value_le (f w : Test) {R : ℝ} (r : ∀ v, |f v| ≤ R*w v) (u : ℝ) :
    |P.L f u| ≤ R*P.K w u := by
  apply abs_integral_le_integral_abs.trans
  rw [K,← integral_const_mul]
  refine integral_mono_ae (P.it _ _).abs ((P.K_int w u).const_mul R) (.of_forall fun z => ?_)
  simp only [term]
  rw [abs_mul,mul_left_comm R]
  exact mul_le_mul_of_nonneg_left (r _) (abs_nonneg _)

lemma slope_le (f : C1) (w : Test) {R : ℝ} (r : ∀ v, |f.slope v| ≤ R*w v) (u : ℝ) :
    |∫ z, P.jet f u z ∂P.law| ≤ P.mass*‖f.val‖ + R*P.J w u := by
  have e : P.mass*‖f.val‖ = ∫ _z, ‖f.val‖ ∂P.law := by simp [mass,integral_const,smul_eq_mul]
  apply abs_integral_le_integral_abs.trans
  rw [e,J,← integral_const_mul,← integral_add (integrable_const _) ((P.J_int w u).const_mul R)]
  refine integral_mono_ae (P.ij _ _).abs ((integrable_const _).add ((P.J_int w u).const_mul R)) ?_
  filter_upwards [P.regular] with z h
  simp only [jet]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (P.c u z)),mul_left_comm R]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (h.2 u).2.2.2).trans
    (f.val.norm_coe_le_norm _)) (mul_le_mul_of_nonneg_left (r _) (sq_nonneg _))

end SparseLaw.Slope.LogInsert.Branch
