module

public import SparseLaw.Slope.Selection
public import SparseLaw.Flow.Continuous

@[expose] public section


/-! # A conditional representation of each interior radial value

Selection is along an arbitrary vanishing sequence of widths at the
specified price. Different selections have the same radial observable.
No uniqueness of the conditional message law is assumed.
-/
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Stationary Stationary.Tree SpectralEdge
variable {d : ℝ≥0} {q : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]

theorem selected_radial (hd : 1 < (d:ℝ)) (hw : ModelEdge.Weak d μ)
    (hq : q ∈ Ioo (0:ℝ) 1) {v : ℕ → ℝ} (hv : ∀ n, 0 < v n) (V : Tendsto v atTop (𝓝 0)) :
    ∃ (a : RealLaw) (φ : ℕ → ℕ) (s : ℝ) (z b o : RealLaw), StrictMono φ ∧
      Tendsto (fun n => pm ⟨physical d q (v (φ n)),
        (stationary_spec (zero_lt_one.trans hd) hq.1 (hv _)).2.1.prob⟩) atTop (𝓝 (pm a)) ∧
      Fixed d q 0 a.law ∧ Conditioned d q a s z b o ∧
      1 - MatrixEdge.radial d μ q = s^2 * radial q b := by
  obtain ⟨a,φ,hφ,M,F,nz⟩ := select hd hq (p := fun _ => q) (fun _ => hq.1) tendsto_const_nhds hv V
  obtain ⟨s,z,b,o,C⟩ := condition hd hq.1 F nz
  refine ⟨a,φ,s,z,b,o,hφ,M,F,C,?_⟩
  have dp := zero_lt_one.trans hd
  let m (n : ℕ) : RealLaw := ⟨physical d q (v (φ n)),(stationary_spec dp hq.1 (hv _)).2.1.prob⟩
  have Z : Tendsto (v ∘ φ) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨V.comp hφ.tendsto_atTop, .of_forall fun n => hv _⟩
  have L := stationary_mass (m := m) dp hq.1 (V.comp hφ.tendsto_atTop) (fun n => hv _)
    (fun n => (stationary_spec dp hq.1 (hv (φ n))).2.1) M
  have R := (Flow.regularized_limit hd hw hq.1 (Flow.radial_continuous hd hw hq.1)).comp Z
  exact (tendsto_nhds_unique (R.const_sub 1) L).trans C.mass

end SparseLaw.Slope.Survival
