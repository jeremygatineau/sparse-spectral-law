module

public import SparseLaw.Slope.CornerMoment

@[expose] public section


/-! # Second moment estimates on the conditional probability space -/
open MeasureTheory Set Real
noncomputable section
namespace SparseLaw.Slope.Survival.Corner

structure RMS {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) (a : ℝ) : Prop where
  pos : 0 ≤ a
  meas : Measurable f
  int : Integrable (fun x => f x ^ 2) μ
  bound : (∫ x, f x ^ 2 ∂μ) ≤ a^2

namespace RMS
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} {a b : ℝ}

lemma lp (h : RMS μ f a) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq h.meas.aestronglyMeasurable).mpr h.int

lemma le (h : RMS μ f a) (i : a ≤ b) : RMS μ f b :=
  ⟨h.pos.trans i,h.meas,h.int,h.bound.trans (pow_le_pow_left₀ h.pos i _)⟩

lemma mono (h : RMS μ f a) (m : Measurable g) (e : ∀ᵐ x ∂μ, |g x| ≤ f x) : RMS μ g a := by
  have j : ∀ᵐ x ∂μ, g x ^ 2 ≤ f x ^ 2 := e.mono fun x b => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) b 2
  have i : Integrable (fun x => g x ^ 2) μ :=
    h.int.mono' ((m.pow_const 2).aestronglyMeasurable)
      (j.mono fun _ l => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  exact ⟨h.pos,m,i,(integral_mono_ae i h.int j).trans h.bound⟩

lemma absolute (h : RMS μ f a) : RMS μ (fun x => |f x|) a := by
  refine ⟨h.pos,continuous_abs.measurable.comp h.meas,?_,?_⟩
  · simpa only [sq_abs] using h.int
  · simpa only [sq_abs] using h.bound

lemma mul_mean (h : RMS μ f a) (k : RMS μ g b) :
    |∫ x, f x * g x ∂μ| ≤ a*b := by
  have A : MemLp (fun x => |f x|) (.ofReal 2) μ := by simpa using h.absolute.lp
  have B : MemLp (fun x => |g x|) (.ofReal 2) μ := by simpa using k.absolute.lp
  have i := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun x => abs_nonneg (f x)) (.of_forall fun x => abs_nonneg (g x)) A B
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow,sq_abs] at i
  apply abs_integral_le_integral_abs.trans
  simp only [abs_mul]
  exact i.trans (mul_le_mul ((Real.sqrt_le_sqrt h.bound).trans_eq (Real.sqrt_sq h.pos))
    ((Real.sqrt_le_sqrt k.bound).trans_eq (Real.sqrt_sq k.pos)) (Real.sqrt_nonneg _) h.pos)

lemma int_mul (h : RMS μ f a) (k : RMS μ g b) : Integrable (fun x => f x*g x) μ :=
  h.lp.integrable_mul k.lp

lemma add (h : RMS μ f a) (k : RMS μ g b) : RMS μ (fun x => f x + g x) (a+b) := by
  have i := h.int_mul k
  have w : Integrable (fun x => 2*(f x*g x)+g x^2) μ := (i.const_mul _).add k.int
  have e : (fun x => (f x + g x)^2) =
      fun x => f x ^ 2 + (2 * (f x * g x) + g x ^ 2) := by funext x; ring
  refine ⟨add_nonneg h.pos k.pos,h.meas.add k.meas,?_,?_⟩
  · rw [e]
    exact h.int.add ((i.const_mul _).add k.int)
  rw [show (∫ x, (f x+g x)^2 ∂μ) = ∫ x, f x^2 + (2*(f x*g x)+g x^2) ∂μ from
    congrArg (fun F => ∫ x, F x ∂μ) e,
    integral_add h.int w,integral_add (i.const_mul _) k.int,
    integral_const_mul]
  linarith only [h.bound,k.bound,(abs_le.mp (h.mul_mean k)).2]

lemma scale (h : RMS μ f a) {c : ℝ} (p : 0 ≤ c) : RMS μ (fun x => c*f x) (c*a) := by
  refine ⟨mul_nonneg p h.pos,measurable_const.mul h.meas,?_,?_⟩
  · simpa only [mul_pow] using h.int.const_mul (c^2)
  simp only [mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.bound (sq_nonneg _)

lemma product [IsProbabilityMeasure μ] (h : RMS μ f a) (k : RMS μ g b) :
    RMS (μ.prod μ) (fun x => f x.1 * g x.2) (a*b) := by
  refine ⟨mul_nonneg h.pos k.pos,(h.meas.comp measurable_fst).mul
    (k.meas.comp measurable_snd),?_,?_⟩
  · simp only [mul_pow]
    exact h.int.mul_prod k.int
  simp only [mul_pow]
  rw [integral_prod_mul (fun x => f x^2) (fun x => g x^2)]
  exact mul_le_mul h.bound k.bound (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)

lemma constant [IsProbabilityMeasure μ] : RMS μ (fun _ => 1) 1 := by
  exact ⟨zero_le_one,measurable_const,by simp,by simp⟩

lemma fst [IsProbabilityMeasure μ] (h : RMS μ f a) : RMS (μ.prod μ) (fun z => f z.1) a := by
  simpa using h.product constant

lemma snd [IsProbabilityMeasure μ] (h : RMS μ f a) : RMS (μ.prod μ) (fun z => f z.2) a := by
  simpa using constant.product h

lemma difference {u v : Ω → ℝ} {c d : ℝ} (h : RMS μ f a) (k : RMS μ g b)
    (i : RMS μ u c) (j : RMS μ v d) {A B : ℝ}
    (m : RMS μ (fun x => g x - f x) A) (n : RMS μ (fun x => v x - u x) B) :
    |(∫ x, g x * v x ∂μ) - ∫ x, f x * u x ∂μ| ≤ b*B+A*c := by
  rw [← integral_sub (k.int_mul j) (h.int_mul i)]
  have t := (abs_add_le _ _).trans (add_le_add (k.mul_mean n) (m.mul_mean i))
  rw [← integral_add (k.int_mul n) (m.int_mul i)] at t
  convert t using 2
  exact integral_congr_ae (.of_forall fun _ => by ring)

end RMS
end SparseLaw.Slope.Survival.Corner
