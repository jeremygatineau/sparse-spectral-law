module

public import SparseLaw.Slope.LogInsert
public import SparseLaw.Slightly.Unique
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Harmonic identity at the critical degree

After the independent length factor has been joined to an independent
output, the fresh mark again has law ν. The residual lists have masses
2/3 each at (1,0) and (0,1). Exchange the fresh and residual marks to
restore the sum branch with mass 1/3 and the reciprocal branch with 2/3.
-/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
open Slightly

def atPair (k : ℕ) (t s u z : ℝ) :=
  same 1 1 1 s u t ^ k * kernel 1 (A 1 1 1 s u t) z +
  cross 1 1 1 s u t ^ k * kernel 1 (B 1 1 1 s u t) z

def cubicAction (k : ℕ) (t : ℝ) (p : ℝ≥0∞ × ℝ≥0∞) :=
  2/3 * (atPair k t p.1.toReal 0 p.2.toReal + atPair k t 0 p.1.toReal p.2.toReal)

variable {t y z c : ℝ} {ν : Measure ℝ≥0∞}

private lemma simple (ht : 0 < t) {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hz : 0 ≤ z) :
    atPair 1 t s u z = t*z/(1+(u+z)*(s+t))^2 + t*u^2*z/(1+u*(s+t+z))^2 := by
  obtain ⟨a,b⟩ := harmonic_terms one_pos one_pos hs hu ht hz
  simp only [atPair, pow_one,a,b,V,mul_one,one_mul,div_one]

private lemma restore (ht : 0 < t) (hy : 0 < y) (hz : 0 < z) :
    atPair 1 t y 0 z + atPair 1 t 0 y z + (atPair 1 t z 0 y + atPair 1 t 0 z y) =
      kernel 1 t (y+z) + kernel 1 t (y/(1+y*z)) + kernel 1 t (z/(1+z*y)) := by
  have pair (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      t*a/(1+a*(b+t))^2+t*a^2*b/(1+a*(t+b))^2 = kernel 1 t (a/(1+a*b)) := by
    rw [add_comm b t]
    unfold kernel
    field_simp
    ring
  have sum : t*z/(1+(y+z)*t)^2+t*y/(1+(z+y)*t)^2 = kernel 1 t (y+z) := by
    rw [add_comm z y]
    unfold kernel
    field_simp
    ring
  rw [simple ht hy.le le_rfl hz.le, simple ht le_rfl hy.le hz.le,
    simple ht hz.le le_rfl hy.le, simple ht le_rfl hz.le hy.le, ← sum,
    ← pair y z hy hz, ← pair z y hz hy]
  ring

lemma kernel_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    kernel 1 a b ∈ Icc (0:ℝ) 1 := by
  unfold kernel
  refine ⟨by positivity,?_⟩
  rw [div_one, div_le_one (by positivity)]
  nlinarith [mul_nonneg ha hb]

lemma pair_bound {s u : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hu : 0 ≤ u) (hz : 0 < z) (k : ℕ) :
    atPair k t s u z ∈ Icc (0:ℝ) 2 := by
  have a := kernel_bound (show 0 ≤ A 1 1 1 s u t by unfold A Q V; positivity) hz.le
  have b := kernel_bound (show 0 ≤ B 1 1 1 s u t by unfold B Q V; positivity) hz.le
  obtain ⟨v,w,e,l⟩ := weights one_pos one_pos zero_le_one hs hu ht
  have ca := pow_le_one₀ v.le (show same 1 1 1 s u t ≤ 1 by linarith) (n := k)
  have cb := pow_le_one₀ w (show cross 1 1 1 s u t ≤ 1 by linarith) (n := k)
  exact ⟨add_nonneg (mul_nonneg (pow_nonneg v.le k) a.1) (mul_nonneg (pow_nonneg w k) b.1),
    (add_le_add (mul_le_mul ca a.2 a.1 zero_le_one) (mul_le_mul cb b.2 b.1 zero_le_one)).trans
      (by norm_num)⟩

private lemma strict (ht : 0 < t) (hy : 0 < y) (hz : 0 < z) :
    atPair 2 t y 0 z + atPair 2 t 0 y z < atPair 1 t y 0 z + atPair 1 t 0 y z := by
  have p := squared_strict one_pos one_pos le_rfl ht hy
    (kernel_bound (show 0 ≤ A 1 1 1 0 y t by unfold A Q V; positivity) hz.le).1
    (show 0 < kernel 1 (B 1 1 1 0 y t) z by unfold kernel B Q V; positivity)
  obtain ⟨v,w,e,l⟩ := weights one_pos one_pos zero_le_one hy.le le_rfl ht
  simp only [atPair,pow_one]
  refine add_lt_add_of_le_of_lt (add_le_add ?_ ?_) p
  · apply mul_le_mul_of_nonneg_right _ (kernel_bound (by unfold A Q V; positivity) hz.le).1
    nlinarith
  · simp [cross]

/-- The two critical operators evaluated at H, after forming the fresh
mark from the independent length and the output before the length. -/
theorem cubic_harmonic (F : Fixed c ν) (ht : 0 < t) :
    (∫ z, cubicAction 1 t z ∂ν.prod ν) = (∫ y, kernel 1 t y.toReal ∂mix ν) ∧
    (∫ z, cubicAction 2 t z ∂ν.prod ν) < (∫ y, kernel 1 t y.toReal ∂mix ν) := by
  have := F.prob
  have P : ∀ᵐ z ∂ν.prod ν, (z.1 ≠ 0 ∧ z.1 ≠ ∞) ∧ (z.2 ≠ 0 ∧ z.2 ≠ ∞) :=
    (Measure.quasiMeasurePreserving_fst.ae F.tame.ne).and (Measure.quasiMeasurePreserving_snd.ae F.tame.ne)
  have I (k : ℕ) : Integrable (cubicAction k t) (ν.prod ν) := by
    have M : Measurable (cubicAction k t) := by
      unfold cubicAction atPair kernel A B same cross Q V; fun_prop
    apply Integrable.of_bound M.aestronglyMeasurable 3
    filter_upwards [P] with z hz
    have y := ENNReal.toReal_pos hz.1.1 hz.1.2
    have w := ENNReal.toReal_pos hz.2.1 hz.2.2
    obtain ⟨a,b⟩ := pair_bound ht y.le le_rfl w k
    obtain ⟨i,j⟩ := pair_bound ht le_rfl y.le w k
    rw [Real.norm_eq_abs,abs_le,cubicAction]
    constructor <;> linarith
  let f (y : ℝ≥0∞) := kernel 1 t y.toReal
  have mf : Measurable f := by unfold f kernel; fun_prop
  have J {g : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞} (mg : Measurable g) :
      Integrable (fun z => f (g z)) (ν.prod ν) := by
    refine .of_bound (mf.comp mg).aestronglyMeasurable 1 (.of_forall fun z => ?_)
    obtain ⟨a,b⟩ := kernel_bound ht.le (ENNReal.toReal_nonneg (a := g z))
    rwa [Real.norm_of_nonneg a]
  have e : (∫ z, cubicAction 1 t z ∂ν.prod ν) = ∫ y, f y ∂mix ν := by
    let g (z : ℝ≥0∞ × ℝ≥0∞) := f (har z.1 z.2)
    have l := J add_meas
    have j : Integrable g (ν.prod ν) := J har_meas
    have r : Integrable (fun z => g z.swap) (ν.prod ν) := j.swap
    have m := I 1
    have n : Integrable (fun z => cubicAction 1 t z.swap) (ν.prod ν) := m.swap
    have b : (∫ z, cubicAction 1 t z + cubicAction 1 t z.swap ∂ν.prod ν) =
        ∫ z, 2/3 * (f (z.1 + z.2) + g z + g z.swap) ∂ν.prod ν := by
      apply integral_congr_ae
      filter_upwards [P] with z hz
      obtain ⟨a,b⟩ := hz
      simp only [cubicAction,g,f,Prod.fst_swap,Prod.snd_swap,har_real a.1 a.2 b.2,
        har_real b.1 b.2 a.2,ENNReal.toReal_add a.2 b.2,← mul_add]
      rw [restore ht (ENNReal.toReal_pos a.1 a.2) (ENNReal.toReal_pos b.1 b.2)]
    have L : Integrable (fun z => f (z.1 + z.2) + g z) (ν.prod ν) := l.add j
    rw [integral_add m n,integral_prod_swap,integral_const_mul,integral_add L r,
      integral_add l j,integral_prod_swap] at b
    rw [mix_integral mf l (J har_meas)]
    unfold g at b
    linarith
  refine ⟨e,lt_of_lt_of_eq ?_ e⟩
  have a : ∀ᵐ z ∂ν.prod ν, cubicAction 2 t z < cubicAction 1 t z := by
    filter_upwards [P] with z hz
    exact mul_lt_mul_of_pos_left (strict ht (ENNReal.toReal_pos hz.1.1 hz.1.2)
      (ENNReal.toReal_pos hz.2.1 hz.2.2)) (by norm_num : (0:ℝ) < 2/3)
  refine lt_of_le_of_ne (integral_mono_ae (I 2) (I 1) (a.mono fun _ h => h.le)) fun eq => ?_
  have b := (integral_eq_iff_of_ae_le (I 2) (I 1) (a.mono fun _ h => h.le)).mp eq
  obtain ⟨z,l,r⟩ := (a.and b).exists
  exact l.ne r

end SparseLaw.Slope.LogInsert
