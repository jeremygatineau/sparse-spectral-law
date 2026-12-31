module

public import SparseLaw.Slope.CornerJoint
public import SparseLaw.Slope.CornerRMS

@[expose] public section


/-! # Exact second moment of the centered input difference -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner
open PoissonLaw Stationary Shared
local notation "E" => ENNReal.ofReal

def Δ : StrongDual ℝ Vec := (ContinuousLinearMap.proj true : StrongDual ℝ Vec) -
  (ContinuousLinearMap.proj false : StrongDual ℝ Vec)
lemma md : Measurable Δ := Δ.continuous.measurable
lemma delta (z : Vec) : Δ z = z true-z false := rfl

namespace Coupled
variable {d : ℝ≥0} {D : ℝ} {T : Bool → Trial d D} (C : Coupled T)

def law := (C.V : Measure Vec)
def pair := C.law.prod C.law
instance : IsProbabilityMeasure C.law := C.V.prop
instance : IsProbabilityMeasure C.pair := by unfold pair; infer_instance

lemma transfer {μ : Measure Vec} {i : Bool} {a : RealLaw}
    (h : μ.map (observe i) = a.law) (f : AllMoments a) (k : ℕ) :
    Integrable (fun z => (z i)^k) μ ∧ (∫ z, (z i)^k ∂μ) = moment a k := by
  have j := f k
  have e := (observe_cont i).measurable
  rw [← h,integrable_map_measure (by fun_prop) e.aemeasurable] at j
  exact ⟨j,by rw [moment,← h,integral_map e.aemeasurable (by fun_prop)]; rfl⟩

lemma live (i : Bool) : ∀ᵐ z ∂C.law, 0 < z i := by
  have h := (T i).up.active
  rw [← C.v] at h
  exact ae_of_ae_map (observe_cont i).measurable.aemeasurable h

lemma moments (i : Bool) (k : ℕ) :
    Integrable (fun z => z i ^ k) C.law ∧ (∫ z, z i ^ k ∂C.law) = moment (T i).V k :=
  transfer (a := (T i).V) (C.v i) (T i).vm k

lemma mk_lp {μ : Measure Vec} {i : Bool} {a : RealLaw}
    (h : μ.map (observe i) = a.law) (f : AllMoments a) {k : ℕ} (l : k ≠ 0) :
    MemLp (observe i) (k:ℕ) μ := by
  have t := f.lp l
  rw [← h] at t
  exact (memLp_map_measure_iff (by fun_prop) (observe_cont _).measurable.aemeasurable).mp t

lemma diff_moments : AllMoments (Shared.project (C.A : Measure Vec) Δ) := by
  intro k
  have h (i : Bool) := mk_lp (a := (T i).X) (C.x i) (T i).xm (Nat.succ_ne_zero k)
  have j : MemLp Δ (k+1 : ℕ) (C.A : Measure Vec) := (h true).sub (h false)
  change Integrable _ ((C.A : Measure Vec).map Δ)
  rw [integrable_map_measure (by fun_prop) md.aemeasurable]
  exact AmplitudeEdge.integrable_pow_of_memLp j (Nat.le_succ k)

lemma centered : moment (Shared.project (C.A : Measure Vec) Δ) 1 = 0 := by
  have h (i : Bool) : Integrable (observe i) (C.A : Measure Vec) ∧
      (∫ z, observe i z ∂(C.A : Measure Vec)) = s d := by
    have e := transfer (a := (T i).X) (C.x i) (T i).xm 1
    rw [split_moment (T i).xp (T i).xm one_ne_zero,(T i).unit,mul_one] at e
    simpa only [observe,pow_one] using! e
  rw [one,Shared.project]
  rw [integral_map md.aemeasurable (by fun_prop)]
  change (∫ z, observe true z-observe false z ∂(C.A : Measure Vec)) = 0
  rw [integral_sub (h true).1 (h false).1,(h true).2,(h false).2,sub_self]

lemma square : Integrable (fun z => Δ z ^ 2) C.law := by
  have h (i : Bool) : MemLp (observe i) 2 C.law :=
    (memLp_two_iff_integrable_sq (observe_cont _).aestronglyMeasurable).mpr (C.moments i 2).1
  exact (memLp_two_iff_integrable_sq md.aestronglyMeasurable).mp ((h true).sub (h false))

def a := √(∫ z, Δ z ^ 2 ∂C.law)
lemma ap : 0 ≤ C.a := sqrt_nonneg _
lemma sq : C.a^2 = ∫ z, Δ z ^ 2 ∂C.law := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
lemma dist : RMS C.law Δ C.a := ⟨C.ap,md,C.square,C.sq.ge⟩

lemma variance : moment (Shared.project (C.A : Measure Vec) Δ) 2 = d*(s d*C.a^2) := by
  have h := input_second (T true).dp C.diff_moments
  rw [C.centered,zero_pow (by decide : 2 ≠ (0:ℕ)),zero_add] at h
  have e : moment (mixture d 0 (Shared.project (C.A : Measure Vec) Δ)) 2 = s d*C.a^2 := by
    change (∫ z, z^2 ∂(compound d d 0 (Shared.project (C.A : Measure Vec) Δ)).law) = _
    have i : Integrable (fun x => Δ x ^ 2) (C.V : Measure Vec) := C.square
    have j : Integrable (fun x => Δ x ^ 2) (Measure.dirac (0:Vec)) := integrable_dirac (by simp)
    rw [← projected,integral_map md.aemeasurable (by fun_prop),C.split,
      integral_add_measure (j.smul_measure ENNReal.ofReal_ne_top)
        (i.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure,integral_smul_measure,integral_dirac,map_zero,
      ENNReal.toReal_ofReal (Trial.sp (T true).hd).le,smul_eq_mul,C.sq]
    simp [law]
  rw [e,eq_div_iff (T true).dp.ne',mul_comm] at h
  exact h.symm

end Coupled
end SparseLaw.Slope.Survival.Corner
