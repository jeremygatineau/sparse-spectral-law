module

public import SparseLaw.Slope.Segments

@[expose] public section


/-! # One inverse bound for all averages on nearby segments -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Base
open PoissonLaw Survival
variable (b : Base) {a c : RealLaw} (ha : ∀ᵐ x ∂a.law, 0 ≤ x)
    (hc : ∀ᵐ x ∂c.law, 0 ≤ x) (p : ℝ) (hp : 0 < p) (ρ : Measure UnitSeg) [IsProbabilityMeasure ρ]

lemma avg_bound {F : ℝ × ℝ → ℝ} {x δ : ℝ}
    (i : Integrable F (b.avg ha hc p hp ρ).pair)
    (l : ∀ u, |(∫ z, F z ∂(b.insertLaw _ (blend_nn ha hc u) p hp).pair) - x| ≤ δ) :
    |(∫ z, F z ∂(b.avg ha hc p hp ρ).pair) - x| ≤ δ := by
  change Integrable F ((pairs b.d a c ∘ₖ Kernel.const Unit ρ) ()) at i
  have j : Integrable (fun u => ∫ z, F z ∂pairs b.d a c u) ρ := i.integral_comp
  have h : (∫ z, F z ∂(b.avg ha hc p hp ρ).pair) - x =
      ∫ u, (∫ z, F z ∂pairs b.d a c u) - x ∂ρ := by
    rw [integral_sub j (integrable_const _),integral_const,probReal_univ,one_smul]
    exact congrArg (· - x) (Kernel.integral_comp i)
  rw [h,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C := δ) (.of_forall l)).trans_eq (by simp)

lemma avg_near {δ : ℝ} (l : ∀ u, b.Near (b.insertLaw _ (blend_nn ha hc u) p hp) δ) :
    b.Near (b.avg ha hc p hp ρ) δ := by
  let B := b.avg ha hc p hp ρ
  refine ⟨fun f nf t ht => ?_,fun t ht => ?_,fun M m t ht => ?_⟩
  · exact b.avg_bound ha hc p hp ρ (B.int_test f.val ht) fun u => (l u).1 f nf t ht
  · exact b.avg_bound ha hc p hp ρ (B.J_int ht) fun u => (l u).2.1 t ht
  · have i : Integrable (fun z => kernelW B.d B.q M t z.1 z.2) B.pair :=
      .of_bound (B.k_meas M t).aestronglyMeasurable _ (B.k_bound m ht)
    rw [Probe.KW,← integral_const_mul]
    refine b.avg_bound ha hc p hp ρ (i.const_mul (b.d:ℝ)) fun u => ?_
    rw [integral_const_mul]
    exact (l u).2.2 M m t ht

def UniformSegments (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) (z : RealLaw) : Prop :=
    ∃ C > (0:ℝ), ∃ U ∈ 𝓝 (logLaw z), ∃ V ∈ 𝓝 b.q,
      ∀ p ∈ V, ∃ hp : 0 < p, ∀ μ ∈ U, ∀ ν ∈ U, ∀ ρ : Measure UnitSeg, ∀ [IsProbabilityMeasure ρ],
        ∀ γ ∈ Icc (0:ℝ) 1, ∀ y : C1, ∃! x : C1,
          (b.avg (full_nn hs μ) (full_nn hs ν) p hp ρ).system γ x = y ∧
          ‖x‖ ≤ C*‖y‖

/-- The same neighbourhoods and constant work for every probability
distribution on the segment, in particular the uniform one. -/
theorem segment_inverse {s : ℝ} {z : RealLaw} (H : Split s b.a z) :
    b.UniformSegments s ⟨H.pos,H.le⟩ z := by
  obtain ⟨δ,l,C,c,U⟩ := b.nearby_inverse
  have k : 0 < b.cost := by unfold cost; have := b.dp; positivity
  let ε := δ/b.cost
  have j : 0 < ε := div_pos l k
  have Z := b.price_near j
  have s' : s ∈ Ioc (0:ℝ) 1 := ⟨H.pos,H.le⟩
  refine ⟨C,c,_,weak_close s' (logLaw z) j,_,Z,fun p hp => ⟨hp.1,?_⟩⟩
  intro μ hμ ν hν ρ _
  have G : ∀ u, Close (blend (full s' μ) (full s' ν) u).law b.a.law ε := by
    rw [← full_eq s' H]
    exact Close.segment (full_nn s' μ) (full_nn s' ν) hμ hν
  refine U _ (b.avg_near _ _ _ _ _ fun u => ?_)
  have A := b.perturbed (blend_nn (full_nn s' μ) (full_nn s' ν) u) hp.1 (G u) j.le hp.2
  rwa [show b.cost*ε = δ from mul_div_cancel₀ _ k.ne'] at A

end SparseLaw.Slope.LogInsert.Base
