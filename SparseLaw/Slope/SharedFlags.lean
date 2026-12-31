module

public import SparseLaw.Slope.SharedExtract

@[expose] public section


/-! # The common atom of a vector limit

At fixed degree each coordinate tends to zero on the very same
extinction event. Every closed ball about zero in the joint limit
therefore has mass at least χ. Each marginal has atom exactly χ.
Removing the joint atom leaves positive coordinates simultaneously.
-/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Shared
open Stationary Stationary.Tree PoissonLaw Slightly
local notation "E" => ENNReal.ofReal

variable {I : Type} [Fintype I] {d : ℝ≥0} {q : I → Price} {v : ℕ → ℝ}
    {A : ProbabilityMeasure (Marks I)}

lemma atom_lower (hd : 1 < (d:ℝ)) (p : ∀ n, 0 < v n) (V : Tendsto v atTop (𝓝 0))
    (L : Tendsto (fun n => joint d q (v n)) atTop (𝓝 A)) :
    E (chi d) ≤ (A : Measure (Marks I)) {0} := by
  have H : ∀ᵐ w ∂poisson d, w ∈ extinct d →
      Tendsto (fun n => messageAt d q (v n) w) atTop (𝓝 0) := by
    have M (i : I) := disappears hd (q i).2.1 (p := fun _ => (q i:ℝ))
      (.of_forall fun _ => le_rfl) (fun _ => (q i).2.1) p V
    filter_upwards [ae_all_iff.mpr M] with w h u
    exact tendsto_pi_nhds.mpr fun i => h i u
  have small {S : Set (Marks I)} (c : IsClosed S) (s : S ∈ 𝓝 (0 : Marks I)) :
      poisson d (extinct d) ≤ (A : Measure (Marks I)) S := by
    let R n := {w | ∀ m ≥ n, messageAt d q (v m) w ∈ S}
    have r : Monotone R := fun _ _ h _ j m k => j m (h.trans k)
    have u : extinct d ≤ᵐ[poisson d] ⋃ n, R n := by
      filter_upwards [H] with w h j
      exact mem_iUnion.mpr (eventually_atTop.mp ((h j).eventually s))
    refine (measure_mono_ae u).trans ?_
    rw [r.measure_iUnion]
    refine iSup_le fun n => le_trans ?_
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto L c)
    apply le_limsup_of_le (by isBoundedDefault)
    intro b hb
    obtain ⟨m,i,j⟩ := ((eventually_ge_atTop n).and hb).exists
    refine le_trans ?_ j
    change poisson d (R n) ≤ (poisson d).map (messageAt d q (v m)) S
    rw [Measure.map_apply (message_meas q (zero_lt_one.trans hd) (p m)) c.measurableSet]
    exact measure_mono fun _ h => h m i
  let r := fun n : ℕ => 1/((n:ℝ)+1)
  have a n : 0 < r n := by unfold r; positivity
  let B := fun n => Metric.closedBall (0:Marks I) (r n)
  have eq : ⋂ n, B n = {0} := by
    ext z
    simp only [B,mem_iInter,Metric.mem_closedBall,mem_singleton_iff]
    exact ⟨fun h => dist_le_zero.mp (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat h),
      fun h n => by rw [h,dist_self]; exact (a n).le⟩
  have T := tendsto_measure_iInter_atTop (μ := (A : Measure (Marks I))) (s := B)
    (fun _ => Metric.isClosed_closedBall.measurableSet.nullMeasurableSet)
    (fun _ _ h => Metric.closedBall_subset_closedBall (by unfold r; gcongr)) ⟨0,measure_ne_top _ _⟩
  rw [eq] at T
  rw [chi,ofReal_measureReal]
  exact ge_of_tendsto' T fun n => small Metric.isClosed_closedBall (Metric.closedBall_mem_nhds _ (a n))

theorem common_flags [Nonempty I] (hd : 1 < (d:ℝ)) (p : ∀ n, 0 < v n) (V : Tendsto v atTop (𝓝 0))
    (L : Tendsto (fun n => joint d q (v n)) atTop (𝓝 A))
    (M : ∀ i, (A : Measure (Marks I)).map (observe i) = (law hd (q i)).law) :
    ∃ Z : ProbabilityMeasure (Marks I), Common (I := I) (1-chi d) A Z ∧
      ∀ i, (Z : Measure (Marks I)).map (observe i) = (liveLaw hd (q i)).law := by
  let s := 1-chi d
  have h := (chi_spec hd).1
  have t : 0 < s := sub_pos.mpr h.2
  have w : s ≤ 1 := sub_le_self _ h.1.le
  have z : (A : Measure (Marks I)) {0} = E (chi d) := by
    refine le_antisymm ?_ (atom_lower hd p V L)
    let i := Classical.arbitrary I
    have a := (live_spec hd (q i)).atom
    rw [sub_sub_cancel,← M,Measure.map_apply (observe_cont _).measurable
      (measurableSet_singleton _)] at a
    exact (measure_mono (singleton_subset_iff.mpr (show (0:Marks I) ∈ observe i ⁻¹' {0} from rfl))).trans_eq a
  let R := (A : Measure (Marks I)).restrict ({0}ᶜ)
  have J : (A : Measure (Marks I)) = E (1-s) • Measure.dirac 0 + R := by
    unfold s R
    rw [sub_sub_cancel,← z,← Measure.restrict_singleton,Measure.restrict_add_restrict_compl
      (measurableSet_singleton (0:Marks I))]
  have j : R univ = E s := by
    unfold R
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,
      prob_compl_eq_one_sub (measurableSet_singleton _),z]
    rw [show s = 1-chi d from rfl,ENNReal.ofReal_sub _ h.1.le,ENNReal.ofReal_one]
  have D : IsProbabilityMeasure ((E s)⁻¹ • R) := by
    constructor
    rw [smul_apply,smul_eq_mul,j,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr t).ne'
      ENNReal.ofReal_ne_top]
  let Z : ProbabilityMeasure (Marks I) := ⟨_,D⟩
  have eq : (A : Measure (Marks I)) = E (1-s) • Measure.dirac 0 + E s • (Z : Measure (Marks I)) := by
    change _ = _ + E s • ((E s)⁻¹ • R)
    rw [smul_smul,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr t).ne' ENNReal.ofReal_ne_top,one_smul]
    exact J
  have marg (i : I) : (Z : Measure (Marks I)).map (observe i) = (liveLaw hd (q i)).law := by
    have m := (observe_cont i).measurable
    have k := M i
    rw [eq,Measure.map_add _ _ m,Measure.map_smul _ m.aemeasurable,
      Measure.map_smul _ m.aemeasurable,Measure.map_dirac' m,
      show observe i 0 = 0 from rfl,(live_spec hd (q i)).law] at k
    exact cancel_scale t (cancel_zero k)
  refine ⟨Z,⟨t,w,ae_all_iff.mpr fun i => ?_,eq⟩,marg⟩
  refine ae_of_ae_map (observe_cont i).measurable.aemeasurable (p := fun y => 0 < y) ?_
  rw [marg i]
  exact (live_spec hd (q i)).active

end SparseLaw.Slope.Survival.Shared
