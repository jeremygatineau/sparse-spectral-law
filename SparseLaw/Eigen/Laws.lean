module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import SparseLaw.Eigen.Basic

@[expose] public section


/-! # Laws with countably many coordinates

Tightness of a sequence of random vectors with countably many real coordinates follows from tightness of each
coordinate (`tight_pi`). -/

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Eigen

/-- A sequence of finite measures is tight if this holds for large n. -/
lemma tight_range {E : Type*} [TopologicalSpace E] [TopologicalSpace.IsCompletelyPseudoMetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ : ℕ → Measure E} [∀ n, IsFiniteMeasure (μ n)]
    (h : ∀ ε > 0, ∃ K, IsCompact K ∧ ∀ᶠ n in atTop, (μ n).real Kᶜ ≤ ε) : IsTightMeasureSet (range μ) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε => ?_
  obtain ⟨δ, δ0, hδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  obtain ⟨K, cK, hK⟩ := h δ (by exact_mod_cast δ0)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hK
  choose L cL hL using fun n => isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (isTightMeasureSet_singleton (μ := μ n)) ε hε
  refine ⟨K ∪ ⋃ n ∈ Finset.range N, L n, cK.union ((Finset.range N).isCompact_biUnion fun n _ => cL n), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < N
  · refine (measure_mono (compl_subset_compl.2 fun x hx => ?_)).trans (hL n _ rfl)
    exact mem_union_right _ (mem_iUnion₂.2 ⟨n, Finset.mem_range.2 hn, hx⟩)
  · refine (measure_mono (compl_subset_compl.2 subset_union_left)).trans (le_trans ?_ hδ.le)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) δ.2).2 (hN n (not_lt.1 hn))

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]

lemma tight_real {X : ∀ n, Ω n → ℝ} (mX : ∀ n, Measurable (X n)) (h : BoundedInLaw P X) :
    IsTightMeasureSet (range fun n => (P n).map (X n)) := by
  refine tight_range fun ε hε => ?_
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨closedBall 0 C, isCompact_closedBall _ _, hC.mono fun n hn => ?_⟩
  rw [map_measureReal_apply (mX n) measurableSet_closedBall.compl]
  refine (measureReal_mono fun ω hω => ?_).trans hn
  simpa using hω

/-- Countably many tight coordinates. -/
theorem tight_pi {I : Type*} [Countable I] {X : ∀ n, Ω n → I → ℝ} (mX : ∀ n, Measurable (X n))
    (h : ∀ i, BoundedInLaw P fun n ω => X n ω i) : IsTightMeasureSet (range fun n => (P n).map (X n)) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε => ?_
  obtain ⟨δ, δ0, hδ⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' I
  have mi (n i) : Measurable fun ω => X n ω i := (measurable_pi_apply i).comp (mX n)
  choose K cK hK using fun i => isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (tight_real (fun n => mi n i) (h i)) (δ i) (δ0 i)
  refine ⟨Set.pi univ K, isCompact_univ_pi cK, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [Measure.map_apply (mX n) (isCompact_univ_pi cK).measurableSet.compl]
  calc _ ≤ P n (⋃ i, {ω | X n ω i ∉ K i}) := measure_mono fun ω hω => by
        by_contra c
        rw [mem_iUnion, not_exists] at c
        exact hω fun i _ => not_not.1 fun h => c i h
    _ ≤ ∑' i, P n {ω | X n ω i ∉ K i} := measure_iUnion_le _
    _ ≤ ∑' i, δ i := tsum_le_tsum fun i => by
        have := hK i _ ⟨n, rfl⟩
        dsimp only at this
        rwa [Measure.map_apply (mi n i) (cK i).measurableSet.compl] at this
    _ ≤ ε := hδ.le

end SparseLaw.Eigen
