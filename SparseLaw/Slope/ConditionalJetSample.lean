module

public import SparseLaw.Slope.ConditionalJetZero
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.CDF

@[expose] public section


/-! # Realizing the prescribed boundary law with no extra randomness

A label sequence is atomless even though its coordinates are discrete.
The probability integral transform therefore supplies an initial sample
on this same tree. Iteration uses disjoint subtrees for the children.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet
open Stationary.Tree

private lemma transform (ν : Measure ℝ) [IsProbabilityMeasure ν] (atom : ∀ x, ν {x} = 0) :
    ∃ F : ℝ → I, MeasurePreserving F ν volume := by
  have c : Continuous (cdf ν) := by
    refine continuous_iff_continuousAt.mpr fun x =>
      (monotone_cdf ν).continuousAt_iff_leftLim_eq_rightLim.mpr ?_
    rw [(cdf ν).rightLim_eq]
    have e := (cdf ν).measure_singleton x
    rw [measure_cdf,atom,eq_comm,ENNReal.ofReal_eq_zero,sub_nonpos] at e
    exact le_antisymm ((monotone_cdf ν).leftLim_le le_rfl) e
  have full (u : ℝ) (h : 0 < u) (k : u < 1) : ∃ x, cdf ν x = u := by
    obtain ⟨a,p⟩ := ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds h)).exists
    obtain ⟨b,q⟩ := ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds k)).exists
    exact intermediate_value_univ a b c ⟨p.le,q.le⟩
  let F (x : ℝ) : I := ⟨cdf ν x,cdf_nonneg ν x,cdf_le_one ν x⟩
  have m : Measurable F := c.measurable.subtype_mk
  refine ⟨F,m,(ν.map F).ext_of_Iic volume fun t => ?_⟩
  rw [Measure.map_apply m measurableSet_Iic,unitInterval.volume_Iic,
    ← ofReal_measureReal (measure_ne_top ν _)]
  congr 1
  let S := F ⁻¹' Iic t
  change ν.real S = (t:ℝ)
  apply le_antisymm
  · by_contra! h
    obtain ⟨u,a,b⟩ := exists_between h
    obtain ⟨x,hx⟩ := full u (t.property.1.trans_lt a) (b.trans_le measureReal_le_one)
    have sub : S ⊆ Iic x := fun y hy => le_of_not_gt fun e =>
      (show cdf ν y ≤ t from hy).not_gt (a.trans_le (hx ▸ (monotone_cdf ν) e.le))
    rw [ProbabilityTheory.cdf_eq_real] at hx
    exact b.not_ge ((measureReal_mono sub).trans_eq hx)
  · by_contra! h
    obtain ⟨u,a,b⟩ := exists_between h
    obtain ⟨x,hx⟩ := full u (measureReal_nonneg.trans_lt a) (b.trans_le t.property.2)
    have sub : Iic x ⊆ S := fun y hy =>
      show cdf ν y ≤ t from ((monotone_cdf ν) hy).trans (hx.trans_le b.le)
    rw [ProbabilityTheory.cdf_eq_real] at hx
    exact a.not_ge (hx.symm.trans_le (measureReal_mono sub))

namespace Parameters
variable (P : Parameters)

lemma atom_bound : ∃ c < (1:ENNReal), ∀ u, P.law {u} ≤ c := by
  have pos (j : ℕ) : 0 < P.law {(2,0,j)} := by
    let z : Index := ((2,0),j)
    have a : 0 < (P.intensity:ℝ) := mul_pos P.dp P.hs
    have r : 0 < P.r := mul_pos P.dp (sq_pos_of_pos (sub_pos.mpr P.survival_lt))
    have b := sub_pos.mpr P.lt
    have t := P.mp
    have e : 0 < P.prob z := by
      simp only [z,prob,count,length,poissonWeight]
      norm_num
      positivity
    refine lt_of_lt_of_le ?_ (Measure.le_sum (fun i => ENNReal.ofReal (P.prob i) •
      Measure.dirac (label i)) z {(2,0,j)})
    simpa [z,label] using ENNReal.ofReal_pos.mpr e
  let A : Set Label := {(2,0,0)}
  let B : Set Label := {(2,0,1)}
  have lt (s : Set Label) (m : MeasurableSet s) (h : 0 < P.law s) : P.law sᶜ < 1 := by
    rw [prob_compl_eq_one_sub m]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h.ne'
  refine ⟨max (P.law Aᶜ) (P.law Bᶜ),max_lt (lt A (by simp [A]) (pos 0))
    (lt B (by simp [B]) (pos 1)),fun u => ?_⟩
  by_cases h : u = (2,0,0)
  · subst u
    exact (measure_mono (show {(2,0,0)} ⊆ Bᶜ by simp [B])).trans (le_max_right _ _)
  exact (measure_mono (show {u} ⊆ Aᶜ by simpa [A] using Ne.symm h)).trans (le_max_left _ _)

lemma atomless (w : Forest Label) : P.env {w} = 0 := by
  obtain ⟨c,p,h⟩ := P.atom_bound
  apply le_antisymm _ bot_le
  refine ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one p)
    (.of_forall fun n => ?_)
  have sub : {w} ⊆ Set.pi (Finset.range n : Set ℕ) (fun i => {w i}) := by
    rintro _ rfl i _
    exact rfl
  refine (measure_mono sub).trans ?_
  rw [env,envMeasure,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simpa using Finset.prod_le_prod (s := Finset.range n) (fun i _ => h (w i))

theorem sample (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∃ Y : Forest Label → ℝ, MeasurePreserving Y P.env ν := by
  let f := embeddingReal (Forest Label)
  have mf := measurableEmbedding_embeddingReal (Forest Label)
  have a (x : ℝ) : P.env.map f {x} = 0 := by
    rw [Measure.map_apply mf.measurable (measurableSet_singleton _)]
    by_cases h : x ∈ range f
    · obtain ⟨w,rfl⟩ := h
      rw [show f ⁻¹' {f w} = {w} by ext y; exact mf.injective.eq_iff]
      exact P.atomless w
    rw [Set.preimage_singleton_eq_empty.mpr h,measure_empty]
  let : IsProbabilityMeasure (P.env.map f) := ⟨by rw [Measure.map_apply mf.measurable MeasurableSet.univ,preimage_univ,measure_univ]⟩
  obtain ⟨F,hF⟩ := transform _ a
  obtain ⟨G,mG,eG⟩ := ν.exists_measurable_map_eq
  have g : MeasurePreserving G volume ν := ⟨mG,eG⟩
  exact ⟨G ∘ F ∘ f,g.comp (hF.comp ⟨mf.measurable,rfl⟩)⟩

end Parameters
end SparseLaw.Slightly.ConditionalJet
