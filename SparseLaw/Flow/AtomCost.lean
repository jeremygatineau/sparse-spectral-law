module

public import SparseLaw.Flow.InsertRoot

@[expose] public section


/-! # Directed flows on the Poisson tree

A flow is a measurable edge rule with equal outgoing and incoming loads of at
most one. The mass missing at a vertex is its diagonal. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace SparseLaw.Flow

/-- A directed flow. The residual diagonal is the same at the row and the column.
The edge rule is evaluated on the two environments left after deletion. -/
structure IsFlow (d : ℝ≥0) (s : Star → ℝ) (f : Edge → ℝ) : Prop where
  ms : Measurable s
  mf : Measurable f
  bs : ∀ᵐ w ∂roots d, s w ∈ Set.Icc (0 : ℝ) 1
  bf : ∀ᵐ e ∂edges d, f e ∈ Set.Icc (0 : ℝ) 1
  out : ∀ᵐ w ∂roots d, s w + incident f w = 1
  into : ∀ᵐ w ∂roots d, s w + incident (f ∘ Prod.swap) w.swap = 1

lemma swap_roots (d : ℝ≥0) : MeasurePreserving Prod.swap (roots d) (roots d) :=
  ⟨measurable_swap, Measure.prod_swap⟩
lemma swap_edges (d : ℝ≥0) : MeasurePreserving Prod.swap (edges d) (edges d) :=
  ⟨measurable_swap, Measure.prod_swap⟩

lemma swap_integral {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    (g : α × α → ℝ) : (∫ w, g w.swap ∂μ.prod μ) = ∫ w, g w ∂μ.prod μ :=
  integral_prod_swap g

lemma unit_int {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {g : α → ℝ} (mg : Measurable g) (hg : ∀ᵐ w ∂μ, g w ∈ Set.Icc (0:ℝ) 1) :
    Integrable g μ :=
  .of_bound mg.aestronglyMeasurable 1 (hg.mono fun _ h => by rw [Real.norm_of_nonneg h.1]; exact h.2)

end SparseLaw.Flow
