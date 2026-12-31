module

public import SparseLaw.Slope.CriticalLive

@[expose] public section


/-! # Conditional log laws at the critical face

The finite positive support of the cubic law makes both changes of
coordinates continuous almost surely. Thus there is no loss at zero or
at infinity when moving from compactified tests to the log axis.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival
open Stationary Stationary.Tree PoissonLaw Slightly LogInsert

variable {x : ℝ}

def cubicLaw (p : 0 < x) : RealLaw where
  law := (fix (x-1)).map ENNReal.toReal
  prob := (Measure.isProbabilityMeasure_map_iff ENNReal.measurable_toReal.aemeasurable).mpr
    (fix_fixed p).prob

lemma cubic_pos (p : 0 < x) : ∀ᵐ y ∂(cubicLaw p).law, 0 < y := by
  refine (ae_map_iff ENNReal.measurable_toReal.aemeasurable measurableSet_Ioi).mpr ?_
  exact (fix_fixed p).tame.ne.mono fun _ h => ENNReal.toReal_pos h.1 h.2

lemma real_limit {μ : ℕ → Measure ℝ≥0∞} [∀ n, IsProbabilityMeasure (μ n)] (p : 0 < x)
    (L : WeakTo μ (fix (x-1))) :
    Tendsto (fun n => (toP (μ n)).map ENNReal.toReal) atTop (𝓝 (pm (cubicLaw p))) := by
  have := (fix_fixed p).prob
  refine tendsto_of_forall_isClosed_limsup_le' fun F hF => ?_
  let S := ENNReal.toReal ⁻¹' F
  have E : closure S =ᵐ[fix (x-1)] S := by
    filter_upwards [(fix_fixed p).tame.ne] with y h
    refine ⟨fun j => ?_,fun j => subset_closure (s := S) j⟩
    obtain ⟨w,k,V⟩ := mem_closure_iff_seq_limit.mp j
    exact hF.mem_of_tendsto ((ENNReal.continuousAt_toReal h.2).tendsto.comp V) (.of_forall k)
  change limsup (fun n => (μ n).map ENNReal.toReal F) atTop ≤ (fix (x-1)).map ENNReal.toReal F
  simp only [Measure.map_apply ENNReal.measurable_toReal hF.measurableSet]
  rw [← measure_congr E]
  exact (limsup_le_limsup (.of_forall fun _ => measure_mono subset_closure)).trans
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (weak_iff.mp L) isClosed_closure)

namespace Critical
variable (P : Critical x)

theorem live_real : Tendsto (fun n => pm (P.z n)) atTop (𝓝 (pm (cubicLaw P.pos))) := by
  refine (real_limit P.pos P.live).congr fun n => ?_
  apply Subtype.ext
  change ((P.z n).law.map ENNReal.ofReal).map ENNReal.toReal = (P.z n).law
  rw [Measure.map_map ENNReal.measurable_toReal ENNReal.measurable_ofReal]
  exact (Measure.map_congr (g := id) ((P.split n).active.mono fun _ h =>
    ENNReal.toReal_ofReal h.le)).trans Measure.map_id

theorem live_logs : Tendsto (fun n => logLaw (P.z n)) atTop (𝓝 (logLaw (cubicLaw P.pos))) :=
  log_limit (cubic_pos P.pos) P.live_real

lemma exists_path (p : 0 < x) :
    ∃ P : Critical x, ∀ n, (1-(P.p n:ℝ))/P.ε n = x := by
  let e := fun n : ℕ => 1/(x+1)*(1/((n:ℝ)+1))
  have h n : 0 < e n := by unfold e; positivity
  have w n : e n*x < 1 := by
    have : (0:ℝ) ≤ n := by positivity
    unfold e
    field_simp
    nlinarith
  have E : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/(x+1))
  let d := fun n => (1+e n).toNNReal
  let q : ℕ → Price := fun n => ⟨1-e n*x,sub_pos.mpr (w n),sub_lt_self _ (mul_pos (h n) p)⟩
  have u n : (d n:ℝ) = 1+e n := Real.coe_toNNReal _ (by have := h n; positivity)
  have D : Tendsto (fun n => (d n:ℝ)) atTop (𝓝 1) := by simpa only [u,add_zero] using E.const_add 1
  have j n : (1-(q n:ℝ))/((d n:ℝ)-1) = x := by
    rw [u,add_sub_cancel_left]
    change (1-(1-e n*x))/e n = _
    rw [sub_sub_cancel,mul_div_cancel_left₀ _ (h n).ne']
  exact ⟨⟨d,q,fun n => by rw [u]; linarith [h n],D,p,tendsto_const_nhds.congr fun n => (j n).symm⟩,j⟩

end Critical
end SparseLaw.Slope.Survival
