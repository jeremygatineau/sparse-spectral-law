module

public import SparseLaw.Slope.GeometricSegment

@[expose] public section


/-! # The price term is supported on the surviving numerator -/
open MeasureTheory Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Segment
open Survival PoissonLaw Stationary
variable {b : Base} {s p q : ℝ} {a c y z : RealLaw}

theorem active_price (hp : 0 < p) (hq : 0 < q) (F : Fixed b.d q 0 a.law)
    (h : Split s a y) (k : Test) :
    |price b.d a q p (anti k)| ≤ s*(‖k‖ * |log p-log q|) := by
  let B : Base := ⟨b.d,q,a,b.hd,hq,F,nz h⟩
  let A := (univ : Set ℝ) ×ˢ Ioi (0:ℝ)
  have m : MeasurableSet A := MeasurableSet.univ.prod measurableSet_Ioi
  obtain ⟨z,H,_⟩ := h.inputs F b.dp hq
  have g : B.pair.real A = s := by
    rw [Base.pair,measureReal_prod_prod,probReal_univ,one_mul]
    exact H.real_pos
  unfold price
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((integrable_const (‖k‖ * |log p-log q|)).indicator m) ?_).trans_eq ?_
  · filter_upwards [B.nn] with v i
    rcases i.2.eq_or_lt with e | l
    · simp [A,message,← e]
    rw [indicator_of_mem (show v ∈ A from ⟨mem_univ _,l⟩)]
    exact (diff_bound (K := ‖k‖₊) (anti_deriv k) k.norm_coe_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (price_bound hp hq i) (norm_nonneg _))
  rw [integral_indicator_const _ m,smul_eq_mul]
  exact congrArg (· * (‖k‖ * |log p-log q|)) g

lemma linear_live (z : RealLaw) (k : C1) (r : ℝ) :
    live z (anti (r • k : C1).val) = r * live z (anti k.val) := by
  change (∫ x, (∫ u in (0:ℝ)..log x, r*k.val u) ∂z.law) = _
  simp_rw [intervalIntegral.integral_const_mul]
  exact integral_const_mul _ _

def centredLaw (n : ℕ) (z : RealLaw) := Weak.centre n (z.law.map log)

lemma read_law {n : ℕ} (f : Weak.UnitTest n) (h : Integrable log z.law) :
    Weak.eval f (centredLaw n z) = live z (anti f.k.val) := by
  have i : Integrable (fun x => x) (z.law.map log) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable measurable_log.aemeasurable).mpr h
  rw [centredLaw,Weak.centred i,integral_map measurable_log.aemeasurable
    (anti_cont f.k.val).aestronglyMeasurable]
  rfl

end SparseLaw.Slope.LogInsert.Segment
