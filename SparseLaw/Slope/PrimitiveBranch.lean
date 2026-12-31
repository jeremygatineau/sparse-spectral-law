module

public import SparseLaw.Slope.PrimitiveMaps

@[expose] public section


/-! # One insertion, measured in the completed norm

Subtract the output at log mark zero before taking the expectation.
The resulting point difference has norm at most |u| for each branch.
This estimate does not use a moment of the residual law.
-/
open MeasureTheory Set Filter Topology Real
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Branch
open Weak
variable {Ω : Type} [MeasurableSpace Ω] (P : Branch Ω)

lemma next_dist (u v : ℝ) :
    ∀ᵐ z ∂P.law, |P.next u z-P.next v z| ≤ |u-v| := by
  filter_upwards [P.regular] with z hz
  simpa using diff_bound (K := 1) (fun x => (hz.2 x).1) (fun x => (hz.2 x).2.2.1) u v

def insertion (n : ℕ) (u : ℝ) (z : Ω) : Law n :=
  point n (P.next u z) - point n (P.next 0 z)

lemma insertion_bound (n : ℕ) (u : ℝ) : ∀ᵐ z ∂P.law, ‖P.insertion n u z‖ ≤ |u| := by
  filter_upwards [P.next_dist u 0] with z h
  rw [sub_zero] at h
  exact (point_dist n _ _).trans h

lemma insertion_int (n : ℕ) (u : ℝ) : Integrable (P.insertion n u) P.law := by
  have s (v : ℝ) := (point_cont n).stronglyMeasurable.comp_measurable (P.mn v)
  exact .of_bound ((s u).sub (s 0)).aestronglyMeasurable _ (P.insertion_bound n u)

def turn (n : ℕ) (u : ℝ) := ∫ z, P.insertion n u z ∂P.law

lemma turn_dist (n : ℕ) (u v : ℝ) : ‖P.turn n u-P.turn n v‖ ≤ P.mass*|u-v| := by
  rw [turn,turn,← integral_sub (P.insertion_int n u) (P.insertion_int n v)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have i := (P.insertion_int n u).sub (P.insertion_int n v)
  suffices t : (∫ z, ‖P.insertion n u z-P.insertion n v z‖ ∂P.law) ≤
      ∫ _z, |u-v| ∂P.law by simpa [mass,integral_const,smul_eq_mul] using t
  refine integral_mono_ae i.norm (integrable_const _) ?_
  filter_upwards [P.next_dist u v] with z h
  simp only [insertion,sub_sub_sub_cancel_right]
  exact (point_dist n _ _).trans h

lemma turn_int (n : ℕ) {μ : Measure ℝ} (h : Integrable (fun u => u) μ) :
    Integrable (P.turn n) μ := by
  have l : LipschitzWith ⟨P.mass,P.mass_nn⟩ (P.turn n) := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [dist_eq_norm,Real.dist_eq]
    exact P.turn_dist n u v
  apply (h.abs.const_mul P.mass).mono' l.continuous.stronglyMeasurable.aestronglyMeasurable
  refine .of_forall fun u => ?_
  have t : P.turn n 0 = 0 := by simp [turn,insertion]
  simpa only [t,sub_zero] using P.turn_dist n u 0

theorem primitive (k : C1) (u : ℝ) :
    (∫ z, anti k.val (P.next u z) - anti k.val (P.next 0 z) ∂P.law) =
      anti (P.operator k).val u := by
  let G := fun v z => anti k.val (P.next v z) - anti k.val (P.next 0 z)
  let F := fun v => ∫ z, G v z ∂P.law
  have a (v : ℝ) := (anti_cont k.val).measurable.comp (P.mn v)
  have m (v : ℝ) : Measurable (G v) := (a v).sub (a 0)
  have i (v : ℝ) : Integrable (G v) P.law := by
    refine .of_bound (m v).aestronglyMeasurable (‖k.val‖*|v|) ?_
    filter_upwards [P.next_dist v 0] with z b
    rw [sub_zero] at b
    exact (diff_bound (K := ‖k.val‖₊) (anti_deriv k.val) k.val.norm_coe_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left b (norm_nonneg _))
  have d (v : ℝ) : HasDerivAt F ((P.operator k).val v) v := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := G) (F' := P.term k.val) (x₀ := v) (s := univ) (bound := fun _ => ‖k.val‖)
      univ_mem (.of_forall fun x => (m x).aestronglyMeasurable) (i v)
      (P.mt _ _).aestronglyMeasurable ?_ (integrable_const _) ?_).2
    · filter_upwards [P.regular] with z b x _
      rw [Real.norm_eq_abs,term,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (b.2 x).2.2.1).trans
        (k.val.norm_coe_le_norm _)
    filter_upwards [P.regular] with z b x _
    exact ((((anti_deriv k.val _).comp x (b.2 x).1).sub_const _).congr_deriv (mul_comm _ _))
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := u)
    (fun x _ => d x) ((P.operator k).val.continuous.intervalIntegrable _ _)
  have v : F 0 = 0 := by simp [F,G]
  rw [v,sub_zero] at e
  exact e.symm

theorem eval_turn {n : ℕ} (f : UnitTest n) (u : ℝ) :
    eval f (P.turn n u) = anti (P.operator f.k).val u := by
  rw [turn,← (eval f).integral_comp_comm (P.insertion_int n u)]
  simp only [insertion,map_sub,eval_point]
  exact P.primitive _ _

end SparseLaw.Slope.LogInsert.Branch
