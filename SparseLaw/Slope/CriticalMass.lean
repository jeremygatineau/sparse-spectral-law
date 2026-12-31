module

public import SparseLaw.Slope.CriticalLive

@[expose] public section


/-! # A large live fraction remains separated from zero

For small enough c, at least a prescribed fraction of the surviving law
lies above 2c. The numerator is at least q times the message, so its
unconditional mass above c is at least a prescribed fraction of survival.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival
open Stationary Stationary.Tree PoissonLaw Slightly LogInsert

lemma Split.above {s : ℝ} {a z : RealLaw} (H : Split s a z) {c : ℝ} (p : 0 ≤ c) :
    a.law.real (Ioi c) = s*z.law.real (Ioi c) := by
  rw [measureReal_def,H.law,add_apply,smul_apply,smul_apply,
    Measure.dirac_apply' _ measurableSet_Ioi,indicator_of_notMem (notMem_Ioi.mpr p),
    smul_eq_mul,mul_zero,zero_add,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal H.pos.le]
  rfl

lemma Split.real_pos {s : ℝ} {a z : RealLaw} (H : Split s a z) :
    a.law.real (Ioi 0) = s := by
  rw [H.above le_rfl,measureReal_def,measure_congr
    (show Ioi (0:ℝ) =ᵐ[z.law] univ from H.active.mono fun _ h => ⟨fun _ => trivial,fun _ => h⟩),
    measure_univ,ENNReal.toReal_one,mul_one]

namespace Critical
variable {x : ℝ} (P : Critical x)

lemma many {a : ℝ} (ha : a < 1) : ∃ c > (0:ℝ), ∀ᶠ n in atTop, a ≤ (P.z n).law.real (Ioi (2*c)) := by
  let v := fun n : ℕ => ENNReal.ofReal (1/((n:ℝ)+1))
  have E : Tendsto v atTop (𝓝 0) := by
    simpa [v,Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have U : ⋂ n, Iic (v n) = {(0:ℝ≥0∞)} := by
    ext y
    simp only [mem_iInter,mem_Iic,mem_singleton_iff]
    exact ⟨fun h => le_antisymm (ge_of_tendsto' E h) bot_le,fun h _ => h ▸ bot_le⟩
  have F := fix_fixed P.pos
  have := F.prob
  have H := tendsto_measure_iInter_atTop (μ := fix (x-1)) (s := fun n => Iic (v n))
    (fun _ => measurableSet_Iic.nullMeasurableSet)
    (fun i j h => Iic_subset_Iic.mpr (by unfold v; gcongr)) ⟨0,measure_ne_top _ _⟩
  rw [U,F.zero] at H
  obtain ⟨j,h⟩ := (H.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr
    (sub_pos.mpr ha)))).exists
  let t := 1/((j:ℝ)+1)
  have t0 : 0 < t := by unfold t; positivity
  refine ⟨t/2,half_pos t0,?_⟩
  have W := weak_iff.mp P.live
  have K := eventually_lt_of_limsup_lt ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    W (isClosed_Iic (a := v j))).trans_lt h)
  filter_upwards [K] with n k
  have i : ENNReal.ofReal ⁻¹' Iic (v j) = Iic t := by
    ext u
    exact ENNReal.ofReal_le_ofReal_iff t0.le
  change compact (P.z n) (Iic (v j)) < _ at k
  rw [compact,Measure.map_apply ENNReal.measurable_ofReal measurableSet_Iic,i] at k
  rw [mul_div_cancel₀ t two_ne_zero,← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic]
  have e : (P.z n).law.real (Iic t) ≤ 1-a := ENNReal.toReal_le_of_le_ofReal (sub_pos.mpr ha).le k.le
  linarith

lemma sum_mass {a : ℝ} (ha : a < 1) : ∃ c > (0:ℝ), ∀ᶠ n in atTop, (P.b n).inputs.real (Iic c) ≤ 1-a*P.s n := by
  obtain ⟨c,h,H⟩ := P.many ha
  refine ⟨c,h,?_⟩
  filter_upwards [H,P.q_limit.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with n w q
  let b := P.b n
  have p : (1:ℝ)/2 < b.q := q
  have g : a*P.s n ≤ b.a.law.real (Ioi (2*c)) := by
    rw [(P.split n).above (by positivity),mul_comm a]
    exact mul_le_mul_of_nonneg_left w (P.spos n).le
  have m : b.a.law (Ioi (2*c)) ≤ b.inputs (Ioi c) := by
    have l : b.pair.map (message b.q) = b.a.law := b.law.equation
    rw [← l,Measure.map_apply (measurable_message _) measurableSet_Ioi]
    have j : message b.q ⁻¹' Ioi (2*c) ≤ᵐ[b.pair] univ ×ˢ Ioi c := by
      filter_upwards [b.nn] with z u k
      have a := mul_nonneg u.1 u.2
      have r := add_pos_of_pos_of_nonneg b.hq a
      have y : 2*c * (b.q + z.1*z.2) < z.2 := (lt_div_iff₀ r).mp k
      exact ⟨trivial,show c < z.2 by nlinarith [mul_nonneg h.le a]⟩
    exact (measure_mono_ae j).trans_eq (by rw [Base.pair,Measure.prod_prod,measure_univ,one_mul])
  have R : a*P.s n ≤ b.inputs.real (Ioi c) :=
    g.trans (ENNReal.toReal_mono (measure_ne_top _ _) m)
  rw [← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic] at R
  exact le_sub_comm.mp R

end Critical
end SparseLaw.Slope.Survival
