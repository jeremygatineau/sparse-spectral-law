module

public import SparseLaw.Flow.Atom
public import SparseLaw.Flow.Random
public import SparseLaw.Flow.Continuous
public import SparseLaw.Flow.ConditionalLaw
public import SparseLaw.Dimer.Main

@[expose] public section


/-! # The mass away from zero

Cycle packings, nonzero eigenvalues and flows on the tree give the same number,
one minus the mass at zero. It is asymptotic to 2ε² at mean degree 1 + ε. -/
open MeasureTheory Filter Topology Finset Asymptotics
open scoped NNReal
noncomputable section
namespace SparseLaw.Flow
open SpectralEdge SpectralEdge.ModelEdge Agenda
variable {d : ℝ≥0} {μ : Measure ℂ} [IsProbabilityMeasure μ]

/-- The fraction of nonzero eigenvalues converges in probability. -/
theorem nonzero_fraction (hw : Weak d μ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (Bernoulli.law d n).real {A | δ < |(#{i | eig A i ≠ 0} : ℝ)/n -
      (1 - μ.real {0})|}) atTop (𝓝 0) := by
  refine (zero_fraction d.coe_nonneg hw hδ).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  congr 1
  ext A
  have c := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun i => eig A i = 0
  rw [card_univ, Fintype.card_fin] at c
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : (#{i | eig A i ≠ 0} : ℝ)/n = 1 - (#{i | eig A i = 0} : ℝ)/n := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hn', add_comm]
    exact_mod_cast c
  change δ < |(#{i | eig A i = 0} : ℝ)/n - μ.real {0}| ↔ δ < |(#{i | eig A i ≠ 0} : ℝ)/n - (1 - μ.real {0})|
  rw [e, sub_sub_sub_cancel_left, abs_sub_comm]

/-- **The nonzero mass at a fixed degree.** The largest fraction of vertices covered by
disjoint directed cycles and the fraction of nonzero eigenvalues converge in probability
to 1 - μ({0}). This number is the largest expected throughput of a flow. It is attained by
a symmetric rule that ignores the orders of all lists, and random flows do not exceed it.
Circles of positive radius have no mass. -/
theorem nonzero_mass (hd : 1 < (d:ℝ)) (hw : Weak d μ) :
    (∀ δ > 0, Tendsto (fun n => (Bernoulli.law d n).real
      {A | δ < |(packing (Agenda.Edge A) : ℝ)/n - (1 - μ.real {0})|}) atTop (𝓝 0)) ∧
    (∀ δ > 0, Tendsto (fun n => (Bernoulli.law d n).real
      {A | δ < |(#{i | eig A i ≠ 0} : ℝ)/n - (1 - μ.real {0})|}) atTop (𝓝 0)) ∧
    (∃ s f, IsFlow d s f ∧ (∀ e, f e.swap = f e) ∧ Unordered f ∧
      (∫ w, 1 - s w ∂roots d) = 1 - μ.real {0}) ∧
    (∀ s f, IsFlow d s f → (∫ w, 1 - s w ∂roots d) ≤ 1 - μ.real {0}) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
      (W : Ω → Star) (P : Ω → ℝ) (f g : Ω → ℕ → ℝ), RandomFlow d ρ W P f g →
        (∫ ω, P ω ∂ρ) ≤ 1 - μ.real {0}) ∧
    ∀ r : ℝ, 0 < r → μ {z : ℂ | ‖z‖ = r} = 0 :=
  ⟨fun _ => Dimer.packing_limit hd hw, fun _ => nonzero_fraction hw, unordered_flow hd hw,
    fun s f F => (zero_atom hd hw).2 ⟨s,f,F,rfl⟩, fun _ _ _ _ _ _ _ _ F => F.throughput_le hd hw,
    fun _ => circle_null hd hw⟩

/-- **The nonzero mass near degree one** is asymptotic to 2ε². -/
theorem nonzero_equivalent {μ : ℝ≥0 → Measure ℂ} [∀ d, IsProbabilityMeasure (μ d)]
    (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → Weak d (μ d)) :
    (fun ε : ℝ => 1 - (μ (1+ε).toNNReal).real {0}) ~[𝓝[>] 0] fun ε => 2*ε^2 := by
  have p : ∀ᶠ ε in 𝓝[>] (0:ℝ), 2*ε^2 ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε (h : 0 < ε); positivity
  refine (isEquivalent_iff_tendsto_one p).2 ?_
  have t := (Slightly.nonzero_mass hμ).div_const 2
  rw [div_self two_ne_zero] at t
  refine t.congr fun ε => ?_
  simp only [Slightly.off, Pi.div_apply, div_eq_mul_inv, mul_inv]
  ring

end SparseLaw.Flow
