module

public import SparseLaw.Slope.CornerChange

@[expose] public section


/-! # The centered square with its exact switching probability -/
open MeasureTheory Set Real
open scoped NNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner
open Shared
variable {d : ℝ≥0} {D : ℝ} {T : Bool → Trial d D} {M : ℝ}

structure Bounds (T : Bool → Trial d D) (M : ℝ) : Prop where
  one : 1 ≤ M
  two : ∀ i, moment (T i).V 2 ≤ M
  four : ∀ i, moment (T i).V 4 ≤ M
  low : ∀ i, 1/2 ≤ (T i).lambda
  size : ∀ i, (T i).δ ≤ 2*z T
  small : z T ≤ 1

namespace Coupled
variable (C : Coupled T)

lemma pos : ∀ᵐ v ∂C.law, ∀ i, 0 ≤ v i :=
  ae_all_iff.mpr fun i => (C.live i).mono fun _ p => p.le
lemma pp : ∀ᵐ v ∂C.pair, (∀ i, 0 ≤ v.1 i) ∧ ∀ i, 0 ≤ v.2 i :=
  (Measure.quasiMeasurePreserving_fst.ae C.pos).and (Measure.quasiMeasurePreserving_snd.ae C.pos)

lemma v_rms (b : Bounds T M) (i : Bool) :
    RMS C.law (fun v => v i) (√M) := by
  refine ⟨sqrt_nonneg _,measurable_pi_apply _,(C.moments i 2).1,?_⟩
  rw [(C.moments i 2).2,Real.sq_sqrt (zero_le_one.trans b.one)]
  exact b.two i

lemma v2_rms (b : Bounds T M) (i : Bool) :
    RMS C.law (fun v => (v i)^2) (√M) := by
  have j (x : ℝ) : (x^2)^2 = x^4 := by ring
  refine ⟨sqrt_nonneg _,by fun_prop,?_,?_⟩
  · simp only [j]; exact (C.moments i 4).1
  simp only [j,(C.moments i 4).2,Real.sq_sqrt (zero_le_one.trans b.one)]
  exact b.four i

lemma out_rms (b : Bounds T M) (i : Bool) : RMS C.pair (out T i) (2*√M) := by
  apply ((C.v_rms b i).snd.scale two_pos.le).mono (out_meas _ _)
  filter_upwards [C.pp] with v h
  have j := (T i).f_bound (z := (v.1 i,v.2 i)) ⟨h.1 i,h.2 i⟩
  exact (abs_of_nonneg j.1).trans_le j.2

lemma off_rms (b : Bounds T M) :
    RMS C.law (off T) (lead T*C.a + 4*(s d*h T*√M)) := by
  have p := mul_nonneg (Trial.sp (T true).hd).le (hp T)
  exact ((C.dist.absolute.scale (lead_pos T)).add
    (((C.v_rms b false).scale p).scale (by norm_num : (0:ℝ) ≤ 4))).mono
      (off_meas T) (C.pos.mono fun v r => off_bound T r)

lemma gap_rms (b : Bounds T M) :
    RMS C.pair (gap T) (lead T*C.a + 8*M*(s d*h T+B T+z T*C.a)) := by
  have p := mul_nonneg (Trial.sp (T true).hd).le (hp T)
  have t := C.dist.absolute.scale (T true).dpow.le
  have j := (t.add ((C.v_rms b false).scale (bp T))).product (C.v2_rms b false)
  have l := (C.dist.absolute.snd.scale (lead_pos T)).add
    ((((C.v_rms b false).snd.scale p).add j).scale (by norm_num : (0:ℝ) ≤ 4))
  refine (l.mono (g := gap T) (gap_meas T) (C.pp.mono fun v h => change T h.1 h.2)).le ?_
  have m := zero_le_one.trans b.one
  have r : √M ≤ M := Real.sqrt_le_iff.mpr ⟨m,by nlinarith [b.one]⟩
  have o := mul_nonneg (zp T).le C.ap
  have y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (b.size true) C.ap)
    (Real.sqrt_nonneg M)
  have k := congrArg (fun x => B T*x) (Real.sq_sqrt m)
  linarith only [mul_le_mul_of_nonneg_left r p,mul_le_mul_of_nonneg_left r o,y,k,
    mul_nonneg (bp T) m,mul_nonneg m p]

lemma energy (b : Bounds T M) :
    (d:ℝ)*C.a^2 = (1-s d)*(∫ v, off T v ^ 2 ∂C.law) +
      s d*(∫ v, gap T v ^ 2 ∂C.pair) := by
  have t := C.variance
  have e : moment (Shared.project (C.A : Measure Vec) Δ) 2 =
      (∫ v, gap T v ^ 2 ∂(sums d d (C.A : Measure Vec)).prod (sums d d (C.A : Measure Vec))) := by
    change (∫ v, v^2 ∂(C.A : Measure Vec).map Δ) = _
    rw [integral_map md.aemeasurable (by fun_prop)]
    conv => lhs; rw [← C.fixed,integral_map (mat T).aemeasurable (by fun_prop)]
    rfl
  rw [e,switch (Trial.sp (T true).hd) (Trial.sl (T true).hd) C.split
    (fun y => by simp [gap,out,Trial.F,PoissonLaw.update]) (C.off_rms b).int
      (C.gap_rms b).int] at t
  apply mul_left_cancel₀ (Trial.sp (T true).hd).ne'
  unfold off pair law
  linarith only [t]

end Coupled
end SparseLaw.Slope.Survival.Corner
