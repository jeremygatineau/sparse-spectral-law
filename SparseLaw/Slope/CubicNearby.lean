module

public import SparseLaw.Slope.CubicPairs

@[expose] public section


/-! # A weak neighbourhood of the critical law

The common inverse bound includes every positive law in this
neighbourhood, whether or not it solves the cubic equation.
-/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Cubic
open Slightly PoissonLaw
variable {a : ℝ} {ν : Measure ℝ≥0∞} [IsProbabilityMeasure ν]

theorem near_pairs (F : Fixed a ν) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ z in 𝓝 (a,logLaw (mark ν)),
      ∀ (m : Measure ℝ≥0∞) [IsProbabilityMeasure m], (∀ᵐ x ∂(mark m).law, 0 < x) →
        logLaw (mark m) = z.2 → (data z.1 m).Perturb (data a ν) ε := by
  have j := length_cont.continuousAt (x := a)
  filter_upwards [continuous_snd.continuousAt.eventually (weak_positive _ (mark_pos F) p),
    (j.comp continuous_fst.continuousAt).eventually (weak_positive _ (length_pos a) p)]
    with z m l ω _ t e
  have b := exact_pairs z.1 ω
  refine ⟨p.le,Rel.refl p.le zero_le_one,Rel.refl p.le zero_le_one,
    mark ω,lengthLaw z.1,mark ν,lengthLaw a,⟨b.marks,b.factors,?_⟩,exact_pairs a ν,
    m _ t e,l _ (length_pos z.1) rfl⟩
  intro K v f w y
  exact (b.error v f w y).trans (mul_le_mul_of_nonneg_left p.le v)

theorem neighbourhood (F : Fixed a ν) :
    ∃ C > (0:ℝ), ∀ᶠ z in 𝓝 (a,logLaw (mark ν)),
      ∀ (m : Measure ℝ≥0∞) [IsProbabilityMeasure m], (∀ᵐ x ∂(mark m).law, 0 < x) →
        logLaw (mark m) = z.2 → (data z.1 m).branch.Controlled C := by
  obtain ⟨ε,p,C,k,h⟩ := robust F
  refine ⟨C,k,?_⟩
  filter_upwards [near_pairs F p] with z l m _ t e using h _ (l m t e)

/-- Arbitrary residual measures may be used in the approximation.
The mark is the one remaining contribution, including the divisor. -/
theorem perturb (F : Fixed a ν) {ι : Type*} {l : Filter ι}
    (P : ι → Skipped) (μ κ : ι → RealLaw) (e : ι → ℝ)
    (D : Tendsto (fun i => (P i).d) l (𝓝 1)) (Q : Tendsto (fun i => (P i).q) l (𝓝 1))
    (A : Tendsto (fun i => logLaw (μ i)) l (𝓝 (logLaw (mark ν))))
    (B : Tendsto (fun i => logLaw (κ i)) l (𝓝 (logLaw (lengthLaw a))))
    (pm : ∀ i, ∀ᵐ y ∂(μ i).law, 0 < y) (pk : ∀ i, ∀ᵐ y ∂(κ i).law, 0 < y)
    (E : Tendsto e l (𝓝 0)) (r : ∀ i, (P i).Approx (μ i) (κ i) (e i)) :
    ∀ ε > 0, ∀ᶠ i in l, (P i).Perturb (data a ν) ε := by
  intro ε p
  have t {f : ι → ℝ} (m : ∀ i, 0 < f i) (L : Tendsto f l (𝓝 1)) :
      ∀ᶠ i in l, Rel ε (f i) 1 := by
    have g := (Real.continuousAt_log one_ne_zero).tendsto.comp L
    filter_upwards [g.eventually (Metric.ball_mem_nhds _ p)] with i j
    have c : |log (f i) - log 1| ≤ ε := by simpa [Real.dist_eq] using j.le
    simpa only [exp_log (m i),exp_log one_pos] using Rel.exp_pair c
  filter_upwards [A.eventually (weak_positive _ (mark_pos F) p),
    B.eventually (weak_positive _ (length_pos a) p),t (fun i => (P i).dp) D,
    t (fun i => (P i).qp) Q,E.eventually (gt_mem_nhds p)] with i m n d q v
  refine ⟨p.le,d,q,μ i,κ i,mark ν,lengthLaw a,⟨(r i).marks,(r i).factors,?_⟩,
    exact_pairs a ν,m _ (pm i) rfl,n _ (pk i) rfl⟩
  intro K s f w y
  exact ((r i).error s f w y).trans (mul_le_mul_of_nonneg_left v.le s)

theorem along (F : Fixed a ν) {ι : Type*} {l : Filter ι}
    (P : ι → Skipped) (μ κ : ι → RealLaw) (e : ι → ℝ)
    (D : Tendsto (fun i => (P i).d) l (𝓝 1)) (Q : Tendsto (fun i => (P i).q) l (𝓝 1))
    (A : Tendsto (fun i => logLaw (μ i)) l (𝓝 (logLaw (mark ν))))
    (B : Tendsto (fun i => logLaw (κ i)) l (𝓝 (logLaw (lengthLaw a))))
    (pm : ∀ i, ∀ᵐ y ∂(μ i).law, 0 < y) (pk : ∀ i, ∀ᵐ y ∂(κ i).law, 0 < y)
    (E : Tendsto e l (𝓝 0)) (r : ∀ i, (P i).Approx (μ i) (κ i) (e i)) :
    ∃ C > (0:ℝ), ∀ᶠ i in l, (P i).branch.Controlled C := by
  obtain ⟨ε,p,C,k,h⟩ := robust F
  exact ⟨C,k,(perturb F P μ κ e D Q A B pm pk E r ε p).mono fun i t => h _ t⟩

end SparseLaw.Slope.LogInsert.Cubic
