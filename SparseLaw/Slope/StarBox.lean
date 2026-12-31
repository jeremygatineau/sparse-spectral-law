module

public import SparseLaw.Slope.StarPoint

@[expose] public section


/-! # A common compact rectangle before and after the shift

Each bad coordinate has probability at most a twelfth of the minimum
shift mass. The same union bound after shifting costs at most a quarter.
-/
open MeasureTheory Filter Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.StarBound
open PoissonLaw Shared
local notation "E" => ENNReal.ofReal

lemma tail_box {r B u : ℝ} (p : 0 < r) (h : 0 < u) :
    ∃ a > 0, ∃ b ≥ a, ∀ z : RealLaw, (∀ᵐ y ∂z.law, 0 < y) → twoPowers z r B →
      z.law.real (Icc a b)ᶜ ≤ u := by
  obtain ⟨b,k,j⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop p).eventually (eventually_ge_atTop (2*B/u)))).exists
  have t := one_pos.trans_le k
  refine ⟨b⁻¹,by positivity,b,(inv_le_one_of_one_le₀ k).trans k,fun z H M => ?_⟩
  let f := fun y : ℝ => y^r + y^(-r)
  have R : (Icc b⁻¹ b)ᶜ ≤ᵐ[z.law] {y | b^r ≤ f y} := by
    filter_upwards [H] with y v e
    by_cases w : y ≤ b
    · have s : y < b⁻¹ := lt_of_not_ge fun i => e ⟨i,w⟩
      have l : b ≤ y⁻¹ := (le_inv_comm₀ t v).mpr s.le
      unfold f
      rw [Real.rpow_neg_eq_inv_rpow]
      exact le_add_of_nonneg_of_le (Real.rpow_nonneg v.le _) (Real.rpow_le_rpow t.le l p.le)
    exact (Real.rpow_le_rpow t.le (le_of_not_ge w) p.le).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg v.le _))
  have i : Integrable f z.law := M.1.1.add M.2.1
  have nn : 0 ≤ᵐ[z.law] f := H.mono fun _ l => add_nonneg
    (Real.rpow_nonneg l.le _) (Real.rpow_nonneg l.le _)
  have m := mul_meas_ge_le_integral_of_nonneg nn i (b^r)
  unfold f at m
  rw [integral_add M.1.1 M.2.1] at m
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos t r)
  exact (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae R))
    (Real.rpow_nonneg t.le _)).trans (m.trans (by linarith [M.1.2,M.2.2,(div_le_iff₀ h).mp j]))

lemma box_mass {Z : ProbabilityMeasure Mark} {z : RealLaw} {a b u : ℝ}
    (V : (Z : Measure Mark).map (observe 0) = z.law) (h : z.law.real (Icc a b)ᶜ ≤ u) :
    (three (Z : Measure Mark)).real {w | box a b w}ᶜ ≤ 3*u := by
  let S : Set Mark := observe 0 ⁻¹' Icc a b
  have m : MeasurableSet S := (observe_cont _).measurable measurableSet_Icc
  have i : (Z : Measure Mark).real Sᶜ ≤ u := by
    rw [← V,map_measureReal_apply (observe_cont _).measurable measurableSet_Icc.compl] at h
    exact h
  have e : {w | box a b w} = (S ×ˢ S) ×ˢ S := by ext; simp [S,box,observe,and_assoc]
  have p := measureReal_nonneg (μ := (Z : Measure Mark)) (s := S)
  rw [e,three,probReal_compl_eq_one_sub ((m.prod m).prod m),measureReal_prod_prod,measureReal_prod_prod]
  rw [probReal_compl_eq_one_sub m] at i
  linarith only [i,mul_nonneg (sq_nonneg (1-(Z : Measure Mark).real S))
    (show 0 ≤ (Z : Measure Mark).real S+2 by positivity)]

lemma shifted_mass {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {F : X → X} (m : Measurable F) {a : ℝ} (p : 0 < a) (j : a ≤ 1)
    (L : E a • μ.map F ≤ μ) {S : Set X} (M : MeasurableSet S) (H : μ.real Sᶜ ≤ 3*(a/12)) :
    1/2 ≤ μ.real (S ∩ F ⁻¹' S) := by
  have h := ENNReal.toReal_mono (measure_ne_top μ Sᶜ) (L Sᶜ)
  rw [smul_apply,smul_eq_mul,Measure.map_apply m M.compl,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal p.le] at h
  have T : μ.real (F ⁻¹' Sᶜ) ≤ 1/4 := by
    apply le_of_mul_le_mul_left _ p
    exact h.trans (H.trans_eq (by ring))
  have R := measureReal_union_le (μ := μ) Sᶜ (F ⁻¹' Sᶜ)
  rw [preimage_compl,← compl_inter,probReal_compl_eq_one_sub (M.inter (m M))] at R
  rw [preimage_compl] at T
  linarith

end SparseLaw.Slope.Survival.StarBound
