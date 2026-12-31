module

public import SparseLaw.Slope.LogAdjoint

@[expose] public section


/-! # Comparing two stationary laws by the signed inverse

For any bounded C¹ test k, solve on the segment at the second price.
The difference of the primitives is then exactly the price difference
integrated against the first pair of residual sums.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert
open PoissonLaw Survival Stationary
namespace Segment
variable {b : Base} {s p q : ℝ} {a c y z : RealLaw}

lemma nz (h : Split s a y) : a.law ≠ Measure.dirac 0 := by
  intro j
  have i := h.atom
  rw [j,Measure.dirac_apply_of_mem (mem_singleton _)] at i
  exact (ENNReal.ofReal_lt_one.mpr (sub_lt_self 1 h.pos)).ne i.symm

lemma ianti (i : Integrable log z.law) (k : Test) :
    Integrable (fun x => anti k (log x)) z.law :=
  (i.abs.const_mul ‖k‖).mono' ((anti_cont k).measurable.comp measurable_log).aestronglyMeasurable
    (.of_forall fun _ => anti_le _ _)

lemma price_le (hp : 0 < p) (hq : 0 < q) (A : Fixed b.d q 0 a.law) (k : Test) :
    |price b.d a q p (anti k)| ≤ ‖k‖ * |log p-log q| := by
  unfold price
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ‖k‖ * |log p-log q|) ?_).trans_eq (by simp)
  have n := input_nn b.d le_rfl A.nonneg
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae n,
    Measure.quasiMeasurePreserving_snd.ae n] with v i j
  exact (diff_bound (K := ‖k‖₊) (anti_deriv k) (fun _ => k.norm_coe_le_norm _) _ _).trans
    (mul_le_mul_of_nonneg_left (price_bound hp hq ⟨i,j⟩) (norm_nonneg _))

lemma solve_test (hp : 0 < p) (hq : 0 < q) (A : Fixed b.d q 0 a.law) (C : Fixed b.d p 0 c.law)
    (H : Split s a y) (J : Split s c z) {k f : C1}
    (e : (atSegment b hp A C).system 1 k = f) :
    s*(live z (anti f.val) - live y (anti f.val)) = price b.d a q p (anti k.val) := by
  let P := atSegment b hp A C
  have j := adjoint (b := b) hp hq A C H J k
  have v (m : RealLaw) (i : Integrable log m.law) :
      live m (anti f.val) = live m (anti k.val) - live m (anti (P.operator k).val) := by
    unfold live
    rw [← integral_sub (ianti i k.val) (ianti i (P.operator k).val)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    rw [← e,b.system_apply,one_smul]
    exact intervalIntegral.integral_sub (k.val.continuous.intervalIntegrable _ _)
      ((P.operator k).val.continuous.intervalIntegrable _ _)
  let B : Base := ⟨b.d,q,a,b.hd,hq,A,nz H⟩
  let D : Base := ⟨b.d,p,c,b.hd,hp,C,nz J⟩
  rw [v z (D.live_log_int J),v y (B.live_log_int H)]
  unfold P
  linear_combination j

lemma full_live (H : Split s a y) (hs : s ∈ Ioc (0:ℝ) 1) : full hs (logLaw y) = a := by
  have e := full_eq hs H
  generalize full hs (logLaw y) = m at *
  cases m; cases a; simp_all

end Segment
namespace Base
open Segment

variable (b : Base) {s : ℝ} {z : RealLaw}

def Comparison (s : ℝ) (C : ℝ) (U : Set (ProbabilityMeasure ℝ)) (V : Set ℝ) : Prop :=
  ∀ ⦃a c y w : RealLaw⦄, Split s a y → Split s c w → logLaw y ∈ U → logLaw w ∈ U →
    ∀ ⦃q p : ℝ⦄, 0 < q → p ∈ V → Fixed b.d q 0 a.law → Fixed b.d p 0 c.law →
    ∀ f : C1, |s*(live w (anti f.val)-live y (anti f.val))| ≤ C*‖f‖*|log p-log q|

theorem compare_live (H : Split s b.a z) :
    ∃ C > (0:ℝ), ∃ U ∈ 𝓝 (logLaw z), ∃ V ∈ 𝓝 b.q, b.Comparison s C U V := by
  obtain ⟨L,l,U,u,V,v,D⟩ := b.segment_inverse H
  refine ⟨L,l,U,u,V,v,?_⟩
  intro a c y w A B Y W q p hq pv F G f
  obtain ⟨hp,J⟩ := D p pv
  let hs : s ∈ Ioc (0:ℝ) 1 := ⟨H.pos,H.le⟩
  have e : full hs (logLaw y) = a := full_live A hs
  have j : full hs (logLaw w) = c := full_live B hs
  subst a c
  obtain ⟨k,⟨eq,hk⟩,_⟩ := J _ Y _ W (volume : Measure UnitSeg) 1 ⟨zero_le_one,le_rfl⟩ f
  rw [solve_test (b := b) hp hq F G A B (k := k) eq]
  exact (price_le (b := b) hp hq F k.val).trans
    (mul_le_mul_of_nonneg_right (k.val_le.trans hk) (abs_nonneg _))

end Base
end SparseLaw.Slope.LogInsert
