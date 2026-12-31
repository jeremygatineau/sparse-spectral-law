module

public import SparseLaw.Slope.CriticalPower

@[expose] public section


/-! # Uniform positive and reciprocal moments of surviving messages

Every path approaching degree one at a positive window coordinate
has both estimates for every 0 < r ≤ 1 with r |x−1| < 1.
The estimates survive removal of the common truncation.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw LogInsert LogInsert.Power

def BoundedPower (z : RealLaw) (r K : ℝ) :=
  Integrable (fun x => x^r) z.law ∧ (∫ x, x^r ∂z.law) ≤ K

lemma Split.power {s r K : ℝ} {a z : RealLaw} (H : Split s a z) (n : r ≠ 0)
    (E : ∀ M ≥ 0, (∫ x, T 1 r M x ∂a.law) ≤ s*K) : BoundedPower z r K := by
  have h : ∀ᵐ x ∂z.law, 0 ≤ x := H.active.mono fun _ w => w.le
  have A (M : ℝ) (m : 0 ≤ M) : (∫ x, T 1 r M x ∂z.law) ≤ K := by
    have i : Integrable (T 1 r M) (Measure.dirac 0) := integrable_dirac (by simp)
    have j := Power.int h one_pos r m
    have w := E M m
    rw [H.law,integral_add_measure (i.smul_measure ENNReal.ofReal_ne_top)
      (j.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
      ENNReal.toReal_ofReal H.pos.le,integral_dirac,zero n m,smul_zero,zero_add,smul_eq_mul] at w
    exact le_of_mul_le_mul_left w H.pos
  have i := untruncate h A
  refine ⟨i,?_⟩
  have L : Tendsto (fun j : ℕ => ∫ x, T 1 r j x ∂z.law) atTop (𝓝 (∫ x, x^r ∂z.law)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => x^r)
      (fun j => (mt 1 r j).aestronglyMeasurable) i (fun j => ?_) ?_
    · filter_upwards [h] with x w
      rw [Real.norm_of_nonneg (nonneg one_pos (Nat.cast_nonneg j) w),T,div_one]
      exact min_le_left _ _
    · exact .of_forall fun x => tendsto_const_nhds.congr'
        ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (x^r))).mono fun _ k =>
          by simp [T,min_eq_left k])
  exact le_of_tendsto' L fun _ => A _ (Nat.cast_nonneg _)

def twoPowers (z : RealLaw) (r K : ℝ) := BoundedPower z r K ∧ BoundedPower z (-r) K

def liveConstant (c r δ D : ℝ) :=
  let U := (1/c)^r/δ
  max U ((D*U+D*(1/c)^r)/δ)

lemma constant_pos {c r δ D : ℝ} (h : 0 < c) (k : 0 < δ) : 0 < liveConstant c r δ D :=
  lt_max_of_lt_left (by positivity)

lemma bounds_of_gap (b : Base) {s c r δ D : ℝ} {z : RealLaw} (H : Split s b.a z)
    (h : 0 < c) (p : r ∈ Ioc (0:ℝ) 1) (k : 0 < δ) (hd : (b.d:ℝ) ≤ D) (q : b.q ≤ 1)
    (A : b.inputs.real (Iic c)*b.multiplier b.q r ≤ 1-δ*s)
    (B : b.inputs.real (Iic c)*b.multiplier b.q (-r) ≤ 1-δ*s) :
    twoPowers z r (liveConstant c r δ D) := by
  refine ⟨H.power p.1.ne' (fun _ m => ?_),H.power (neg_ne_zero.mpr p.1.ne') (fun _ m => ?_)⟩
  · exact (b.live_top H h p.1 p.2 k A m).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) H.pos.le)
  exact (b.live_bottom H h p.1 p.2 k hd q A B m).trans
    (mul_le_mul_of_nonneg_left (le_max_right _ _) H.pos.le)

namespace Critical
variable {x : ℝ} (P : Critical x)

theorem moments {r : ℝ} (p : r ∈ Ioc (0:ℝ) 1) (a : r*|x-1| < 1) :
    ∃ K > (0:ℝ), ∀ᶠ n in atTop,
      twoPowers (P.z n) r K := by
  obtain ⟨u,L,w⟩ := exists_between (show (1+r*|x-1|)/2 < 1 by linarith)
  obtain ⟨δ,k,K⟩ := exists_between (sub_pos.mpr L)
  obtain ⟨c,h,M⟩ := P.sum_mass w
  have j : 0 ≤ r*|x-1| := mul_nonneg p.1.le (abs_nonneg _)
  have e : max 0 (r*(x-1)) ≤ r*|x-1| :=
    max_le j (mul_le_mul_of_nonneg_left (le_abs_self _) p.1.le)
  have i : max 0 (-r*(x-1)) ≤ r*|x-1| := by
    rw [neg_mul,← mul_neg]
    exact max_le j (mul_le_mul_of_nonneg_left (neg_le_abs _) p.1.le)
  have l := P.gap (r := r) (δ := δ) (by linarith only [K,e]) M
  have v := P.gap (r := -r) (δ := δ) (by linarith only [K,i]) M
  refine ⟨liveConstant c r δ 2,constant_pos h k,?_⟩
  filter_upwards [l,v,P.degree.eventually (gt_mem_nhds one_lt_two)] with n A B d
  exact bounds_of_gap (P.b n) (P.split n) h p k d.le (P.p n).2.2.le A B

end Critical
end SparseLaw.Slope.Survival
