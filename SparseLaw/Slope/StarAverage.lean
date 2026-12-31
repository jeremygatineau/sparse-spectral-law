module

public import SparseLaw.Slope.StarBox

@[expose] public section


/-! # Averaging the deterministic shift

Keep a compact box of probability at least one half. The second
comparison is dominated in measure by the first one after multiplication
by the shift cost. All integrals here are nonnegative.
-/
open MeasureTheory Filter Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.StarBound
open PoissonLaw Shared
local notation "E" => ENNReal.ofReal

lemma average {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {F : X → X} (m : Measurable F) {a t : ℝ} (p : 0 < a) (j : a ≤ 1) (t0 : 0 ≤ t)
    (L : E a • μ.map F ≤ μ) {S : Set X} (M : MeasurableSet S) (H : 1/2 ≤ μ.real S)
    {f : X → ℝ} (h : Measurable f) (u : ∀ x, 0 ≤ f x)
    (A : ∀ᵐ x ∂μ, x ∈ S → t ≤ f x + f (F x)) :
    E (a*t/4) ≤ ∫⁻ x, E (f x) ∂μ := by
  have V : E (t/2) ≤ (∫⁻ x, E (f x) ∂μ) + ∫⁻ x, E (f (F x)) ∂μ := by
    have W : E (t/2) ≤ ∫⁻ x, S.indicator (fun _ => E t) x ∂μ := by
      rw [lintegral_indicator_const M,← ofReal_measureReal,
        ← ENNReal.ofReal_mul t0,div_eq_mul_one_div]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left H t0)
    rw [← lintegral_add_left h.ennreal_ofReal]
    refine W.trans (lintegral_mono_ae ?_)
    filter_upwards [A] with x i
    by_cases e : x ∈ S
    · rw [indicator_of_mem e,← ENNReal.ofReal_add (u _) (u _)]
      exact ENNReal.ofReal_le_ofReal (i e)
    rw [indicator_of_notMem e]
    exact bot_le
  have T := lintegral_mono' L (le_refl (fun x => E (f x)))
  rw [lintegral_smul_measure,lintegral_map h.ennreal_ofReal m] at T
  have W := mul_le_mul_right V (E a)
  rw [mul_add,← ENNReal.ofReal_mul p.le] at W
  have Z := W.trans (add_le_add (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr j)) T)
  rw [← two_mul,show a*(t/2) = 2*(a*t/4) by ring,ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat] at Z
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by finiteness)).mp Z

variable {d : ℝ≥0} {q : Fin 2 → Price} {Z A : ProbabilityMeasure Mark} {D l a b : ℝ}

def keep (D : ℝ) := exp (-(4*D^2))

lemma keep_le (D : ℝ) : keep D ≤ 1 := exp_le_one_iff.mpr (by nlinarith)

lemma averaged (hd : 1 < (d:ℝ)) (dD : (d:ℝ) ≤ D)
    (p : 0 < l) (L : l ≤ q 0) (k : 0 < a) (b0 : a ≤ b)
    (F : StationaryAt d (prices q) A) (H : Common (I := Fin 2) (1-Survival.chi d) A Z)
    (v : (three (Z : Measure Mark)).real {w | box a b w}ᶜ ≤ 3*(keep D/12)) :
    E (keep D * (rate D l a b * clip ((jumps d:ℝ)*log ((q 0:ℝ)/(q 1:ℝ))))/4) ≤
      meanLoss d q 0 Z := by
  let μ := three (Z : Measure Mark)
  have P : IsProbabilityMeasure μ := by unfold μ three; infer_instance
  have h := shift_le hd dD F H
  have m : MeasurableSet {w | box a b w} :=
    (show Measurable (fun z : Triple Mark => z.1.1 0) by fun_prop) measurableSet_Icc |>.inter
      (((show Measurable (fun z : Triple Mark => z.1.2 0) by fun_prop) measurableSet_Icc).inter
        ((show Measurable (fun z : Triple Mark => z.2 0) by fun_prop) measurableSet_Icc))
  have G := shifted_mass (μ := μ) (mshift d q) (a := keep D) (exp_pos _) (keep_le _) h m v
  have r : 0 < rate D l a b := by have := floor_pos p k b0 (hd.trans_le dD); unfold rate; positivity
  have J : ∀ᵐ w ∂μ, live w := by
    have e : ∀ᵐ w ∂(Z : Measure Mark).prod (Z : Measure Mark), (∀ i, 0 < w.1 i) ∧
        (∀ i, 0 < w.2 i) :=
      (Measure.quasiMeasurePreserving_fst.ae H.active).and
        (Measure.quasiMeasurePreserving_snd.ae H.active)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae e,Measure.quasiMeasurePreserving_snd.ae H.active]
      with w u y using ⟨u.1,u.2,y⟩
  refine average (μ := μ) (mshift d q) (exp_pos _) (keep_le _)
    (mul_nonneg r.le (le_min zero_le_one (sq_nonneg _))) h (m.inter (mshift d q m)) G
    ((cost_meas (zero_lt_one.trans hd) q).comp measurable_prodMk_left) (fun _ => loss_nn _) ?_
  filter_upwards [J] with z j u
  exact shifted_point hd dD L k p j u.1 u.2

end SparseLaw.Slope.Survival.StarBound
