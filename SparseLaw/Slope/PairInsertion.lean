module

public import SparseLaw.Slope.PairWave

@[expose] public section


/-! # The paired insertion formula for bounded tests

After switching the residual sums in the same-side term, the two
insertions use exactly the same residual pair. Removing the common
atom and subtracting the test at mark 1 centers the log primitive.
-/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Segment
open PoissonLaw Survival Stationary
variable (d : ℝ≥0) (q : ℝ) (a c : RealLaw)

lemma symmetric : (R d a c).map Prod.swap = R d a c := by
  ext s hs
  rw [Measure.map_apply measurable_swap hs,R,Kernel.comp_apply,Kernel.const_apply,
    Measure.bind_apply (measurable_swap hs) (pairs _ _ _).measurable.aemeasurable,
    Measure.bind_apply hs (pairs _ _ _).measurable.aemeasurable]
  refine lintegral_congr fun u => ?_
  rw [← Measure.map_apply measurable_swap hs]
  exact congrArg (fun m : Measure Point => m s) Measure.prod_swap

def inserted (P : Measure Point) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ z, f (A d q 1 z.1 z.2 x) + f (B d q 1 z.1 z.2 x) ∂P

variable {K : ℝ} {f : ℝ → ℝ} (mf : Measurable f) (b : ∀ x, |f x| ≤ K)

include mf in
lemma inserted_meas (P : Measure Point) [IsFiniteMeasure P] : Measurable (inserted d q P f) := by
  exact (show Measurable (fun v : ℝ × Point =>
    f (A d q 1 v.2.1 v.2.2 v.1) + f (B d q 1 v.2.1 v.2.2 v.1)) by
    unfold A B Q V; fun_prop).stronglyMeasurable.integral_prod_right'.measurable

include b in
lemma inserted_bound (P : Measure Point) [IsProbabilityMeasure P] (x : ℝ) :
    |inserted d q P f x| ≤ K+K := by
  unfold inserted
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C := K+K)
    (.of_forall fun _ => (norm_add_le _ _).trans (add_le_add (b _) (b _)))).trans_eq (by simp)

def pairTest (P : Measure Point) (f : Point → ℝ) (x : ℝ) :=
  ∫ z, f (z.2,V d z.1 x) + f (V d z.1 x,z.2) ∂P

theorem pair_integral {f : Point → ℝ} (mf : Measurable f) (b : ∀ x, |f x| ≤ K) (m : RealLaw) :
    (∫ z, f z ∂D d m (R d a c)) =
      ∫ x, pairTest d (R d a c) f x ∂m.law := by
  let P := R d a c
  let g := fun v : Point => ∫ z, f (v+z) ∂P
  have mg : Measurable g :=
    (show Measurable (fun v : Point × Point => f (v.1+v.2)) by
      fun_prop).stronglyMeasurable.integral_prod_right'.measurable
  have ig (μ : Measure Point) [IsFiniteMeasure μ] : Integrable g μ := by
    refine .of_bound mg.aestronglyMeasurable K (.of_forall fun v => ?_)
    exact (norm_integral_le_of_norm_le_const (C := K) (.of_forall fun _ => b _)).trans_eq (by simp)
  have h (i : Bool) : Integrable (fun x => g (move d i x)) m.law :=
    (integrable_map_measure mg.aestronglyMeasurable (m_move d i).aemeasurable).mp (ig _)
  rw [D,Measure.conv_comm,integral_conv (f := fun v => f v) (.of_bound mf.aestronglyMeasurable K
    (.of_forall fun _ => b _))]
  change (∫ v, g v ∂(m.law.map (move d true) + m.law.map (move d false))) = _
  rw [integral_add_measure (ig _) (ig _),integral_map (m_move d true).aemeasurable mg.aestronglyMeasurable,
    integral_map (m_move d false).aemeasurable mg.aestronglyMeasurable,← integral_add (h _) (h _)]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  have e : g (move d false x) =
      ∫ z, f (move d false x + z.swap) ∂P := by
    have w := integral_map (μ := P) measurable_swap.aemeasurable
      (f := fun z => f (move d false x + z))
      (mf.comp (by fun_prop)).aestronglyMeasurable
    rw [show P.map Prod.swap = P from symmetric d a c] at w
    exact w
  dsimp only
  rw [e,add_comm]
  unfold pairTest g
  rw [← integral_add (f := fun z : Point => f (move d false x + z.swap))
    (g := fun z => f (move d true x + z)) (.of_bound (mf.comp (by fun_prop)).aestronglyMeasurable K (.of_forall fun _ => b _))
    (.of_bound (mf.comp (by fun_prop)).aestronglyMeasurable K (.of_forall fun _ => b _))]
  apply integral_congr_ae
  exact .of_forall fun z => by
    rcases z with ⟨r,s⟩
    simp [V,move,Prod.mk_add_mk,add_comm]

theorem pair_change {f : Point → ℝ} (mf : Measurable f) (b : ∀ x, |f x| ≤ K) :
    (∫ x, f x ∂inputPair d 0 c) - (∫ x, f x ∂inputPair d 0 a) =
    d * ((∫ x, pairTest d (R d a c) f x ∂c.law) - ∫ x, pairTest d (R d a c) f x ∂a.law) := by
  have e := congrArg (fun m : Measure Point => ∫ z, f z ∂m) (insertion d a c)
  have i (μ : Measure Point) [IsFiniteMeasure μ] :
      Integrable f μ :=
    .of_bound mf.aestronglyMeasurable K (.of_forall fun _ => b _)
  rw [integral_add_measure (i _) (i _),integral_add_measure (i _) (i _),
    integral_smul_measure,integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul,smul_eq_mul,
    pair_integral d a c mf b,pair_integral d a c mf b] at e
  linarith

def output (m : RealLaw) := (inputPair d 0 m).map (message q)

include mf b in
theorem change :
    (∫ x, f x ∂output d q c) - (∫ x, f x ∂output d q a) =
    d * ((∫ x, inserted d q (R d a c) f x ∂c.law) - ∫ x, inserted d q (R d a c) f x ∂a.law) := by
  have e := pair_change d a c (f := f ∘ message q) (mf.comp (measurable_message q)) (K := K)
    (fun x => b _)
  have h : pairTest d (R d a c) (f ∘ message q) = inserted d q (R d a c) f := by
    ext x
    unfold pairTest inserted
    apply integral_congr_ae
    exact .of_forall fun z => by simp [A,B,Q,message,mul_comm]
  rw [h] at e
  rw [output,output,integral_map (measurable_message _).aemeasurable mf.aestronglyMeasurable,
    integral_map (measurable_message _).aemeasurable mf.aestronglyMeasurable]
  exact e

end SparseLaw.Slope.LogInsert.Segment
