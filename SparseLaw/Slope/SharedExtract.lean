module

public import SparseLaw.Slope.SharedLimit

@[expose] public section


/-! # Simultaneous extraction on the common tree

The projected scalar laws of the inputs converge separately. Choose a
compact set in each coordinate, losing at most the prescribed tolerance
divided by the number of coordinates, and extract the joint input law.
-/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Shared
open Stationary Stationary.Tree PoissonLaw Slightly

variable {I : Type} [Fintype I] [Nonempty I] {d : ℝ≥0}

lemma extract {X : ℕ → ProbabilityMeasure (Marks I)} {ν : I → ProbabilityMeasure ℝ}
    (L : ∀ i, Tendsto (fun n => (X n).map (observe i)) atTop (𝓝 (ν i))) :
    ∃ B : ProbabilityMeasure (Marks I), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => X (φ n)) atTop (𝓝 B) := by
  have tight : IsTightMeasureSet (range fun n => (X n : Measure (Marks I))) := by
    apply Eigen.tight_range
    intro ε h
    let e := ε/(Fintype.card I:ℝ)
    have c : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    have e0 : 0 < e := div_pos h c
    have K (i : I) : ∃ S : Set ℝ, IsCompact S ∧
        ∀ n, (X n : Measure (Marks I)).real (observe i ⁻¹' Sᶜ) ≤ e := by
      let Y := fun n => (X n).map (observe i)
      have t := isTightMeasureSet_of_isCompact_closure (S := insert (ν i) (range Y))
        (by rw [(L i).isCompact_insert_range.isClosed.closure_eq]; exact (L i).isCompact_insert_range)
      obtain ⟨S,w,T⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp t _
        (ENNReal.ofReal_pos.mpr e0)
      refine ⟨S,w,fun n => ?_⟩
      have t : (Y n : Measure ℝ).real Sᶜ ≤ e :=
        ENNReal.toReal_le_of_le_ofReal e0.le (T _ ⟨Y n,.inr (mem_range_self n),rfl⟩)
      rw [← map_measureReal_apply (observe_cont i).measurable w.measurableSet.compl]
      exact t
    choose S w T using K
    refine ⟨univ.pi S,isCompact_univ_pi w,.of_forall fun n => ?_⟩
    have u : (univ.pi S)ᶜ ⊆ ⋃ i, observe i ⁻¹' (S i)ᶜ := by
      intro x hx
      by_contra a
      exact hx fun i _ => Classical.byContradiction fun n => a (mem_iUnion.mpr ⟨i,n⟩)
    refine (measureReal_mono u).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    refine (Finset.sum_le_sum (fun i _ => T i n)).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,e]
    exact mul_div_cancel₀ _ c.ne'
  obtain ⟨μ,_,φ,hφ,t⟩ := (isCompact_closure_of_isTightMeasureSet (S := range X)
    (tight.subset (by rintro _ ⟨_,⟨j,rfl⟩,rfl⟩; exact ⟨j,rfl⟩))).tendsto_subseq
      fun j => subset_closure (mem_range_self j)
  exact ⟨μ,φ,hφ,t⟩

theorem selection (hd : 1 < (d:ℝ)) (q : I → Price)
    {v : ℕ → ℝ} (p : ∀ n, 0 < v n) (V : Tendsto v atTop (𝓝 0)) :
    ∃ (A : ProbabilityMeasure (Marks I)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => joint d q (v (φ n))) atTop (𝓝 A) ∧
      StationaryAt d (prices q) A ∧
      ∀ i, (A : Measure (Marks I)).map (observe i) = (law hd (q i)).law := by
  obtain ⟨B,φ,h,L⟩ := extract (X := fun n => input d q (v n)) (input_marginal hd q p V)
  obtain ⟨A,T,F,M⟩ := closed hd q (v := v ∘ φ) (fun n => p _) (V.comp h.tendsto_atTop) L
  exact ⟨A,φ,h,T,F,M⟩

end SparseLaw.Slope.Survival.Shared
