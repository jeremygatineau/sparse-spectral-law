module

public import SparseLaw.Slope.SkippedHarmonic
public import SparseLaw.Slope.Geometric
public import SparseLaw.Slope.Transition

@[expose] public section


/-! # The normalized skipped harmonic identity at every fixed degree

After removing the empty residual pair the independent length still has
to act on the test at its new argument. The fresh live mark is obtained
by multiplying the first branching output by just this dilation. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
open PoissonLaw Survival Slightly
local notation "E" => ENNReal.ofReal

def lengths (d : ℝ≥0) (q r : ℝ) (f : ℝ → ℝ≥0∞) (x : ℝ) :=
  ∑' j : ℕ, (E r)^j * E (1-r) * f (((d:ℝ)*q)⁻¹^j*x)

def residualLaw (d : ℝ≥0) (s : ℝ) (z : RealLaw) :=
  let m := (compound (d*s.toNNReal) d 0 z).law
  (m.prod m).restrict {(0,0)}ᶜ

def shortStep (d : ℝ≥0) (q s : ℝ) (f : ℝ → ℝ≥0∞) (t : ℝ) (k : ℕ) (z : ℝ × ℝ) :=
  E (d * same d q 1 z.1 z.2 t ^ k) *
      lengths d q (skipProb d s) f (A d q 1 z.1 z.2 t) +
  E (d * cross d q 1 z.1 z.2 t ^ k) *
      lengths d q (skipProb d s) f (B d q 1 z.1 z.2 t)

def shortOp (d : ℝ≥0) (q s : ℝ) (z : RealLaw) (k : ℕ) (f : ℝ → ℝ≥0∞) (t : ℝ) :=
  (E (1-skipProb d s))⁻¹ *
    ∫⁻ p, shortStep d q s f t k p ∂residualLaw d s z

variable {d : ℝ≥0} {q r s t : ℝ} {a z o v : RealLaw}

lemma restore_length (h : z.law = skipLaw d q r o) (t : ℝ) :
    lengths d q r (H d o) t = H d z t := by
  unfold H lengths
  rw [h,skipLaw,lintegral_sum_measure]
  apply tsum_congr
  intro j
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map (by unfold kernel; fun_prop) (by fun_prop),
    ← lintegral_const_mul _ (by unfold kernel; fun_prop),
    ← lintegral_const_mul _ (by unfold kernel; fun_prop)]
  refine lintegral_congr fun y => ?_
  unfold kernel
  ring_nf

lemma harmonic_split (h : Split s a z) (d : ℝ≥0) (t : ℝ) : H d a t = E s * H d z t := by
  unfold H
  rw [h.law,lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,
    lintegral_dirac' _ (by unfold kernel; fun_prop)]
  simp [kernel]

lemma harmonic_unroll (h : z.law = E (1-r) • o.law + E r • z.law.map (dilate d q))
    (t : ℝ) : H d z t = E (1-r)*H d o t + E r * H d z (t/(d*q)) := by
  unfold H
  conv_lhs => rw [h]
  rw [lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,smul_eq_mul,
    smul_eq_mul,lintegral_map (by unfold kernel; fun_prop) (by unfold dilate; fun_prop)]
  congr 2
  refine lintegral_congr fun y => ?_
  unfold kernel dilate
  ring_nf

namespace Base
variable (b : Base) (h : Conditioned b.d b.q b.a s z v o)
include h

lemma shorten_eq (ht : 0 < t) :
    shortened b.d b.q b.a t = E s * (E (1-skipProb b.d s)*H b.d o t) := by
  have l := (extinction_margin b.hd h.marks.pos h.survival).2.1
  have r := (geometric_iff l).mpr h.skipped
  have c : E b.d * (b.a.law {0})^2 = E (skipProb b.d s) := by
    rw [h.marks.atom,skipProb,ENNReal.ofReal_mul b.dp.le,
      ENNReal.ofReal_pow (sub_nonneg.mpr h.marks.le)]
  have m : E (skipProb b.d s) * H b.d b.a (t/(b.d*b.q)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (b.hf (div_pos ht (mul_pos b.dp b.hq)).le)
  have j : H b.d b.a t =
      E s * (E (1-skipProb b.d s)*H b.d o t) +
        E (skipProb b.d s) * H b.d b.a (t/(b.d*b.q)) := by
    rw [harmonic_split h.marks,harmonic_split h.marks,harmonic_unroll r t,
      mul_add,mul_left_comm (E s) (E (skipProb b.d s))]
  rw [shortened,c,j,ENNReal.add_sub_cancel_right m]

lemma step_eq (k : ℕ) (t : ℝ) :
    (∫⁻ p in {(0,0)}ᶜ, action b.d b.q b.a t k p ∂inputPair b.d 0 b.a) =
      E s * ∫⁻ p, shortStep b.d b.q s (H b.d o) t k p ∂residualLaw b.d s z := by
  rw [inputPair,h.marks.thin,residualLaw,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun p => ?_
  simp only [action,shortStep,harmonic_split h.marks,restore_length h.skipped,mul_add]
  ring

theorem normalized (ht : 0 < t) :
    shortOp b.d b.q s z 1 (H b.d o) t = H b.d o t ∧
    shortOp b.d b.q s z 2 (H b.d o) t < H b.d o t ∧ 0 < H b.d o t := by
  obtain ⟨K,J,p⟩ := skipped_harmonic b.dp b.hq b.law.nonneg ht b.fixed b.active
  rw [b.shorten_eq h ht] at K J p
  rw [b.step_eq h] at K J
  have a := (ENNReal.ofReal_pos.mpr h.marks.pos).ne'
  have m := ENNReal.ofReal_pos.mpr (sub_pos.mpr (extinction_margin b.hd h.marks.pos h.survival).2.1)
  have E1 := (ENNReal.mul_right_inj a ENNReal.ofReal_ne_top).mp K
  have E2 := lt_of_mul_lt_mul_left' J
  unfold shortOp
  rw [E1,← mul_assoc,ENNReal.inv_mul_cancel m.ne' ENNReal.ofReal_ne_top,one_mul]
  refine ⟨rfl,?_,?_⟩
  · by_contra! g
    apply E2.not_ge
    have j := mul_le_mul_of_nonneg_left g m.le
    rwa [← mul_assoc,ENNReal.mul_inv_cancel m.ne' ENNReal.ofReal_ne_top,one_mul] at j
  · by_contra! l
    rw [nonpos_iff_eq_zero.mp l,mul_zero,mul_zero] at p
    exact p.false

end Base
end SparseLaw.Slope.LogInsert
