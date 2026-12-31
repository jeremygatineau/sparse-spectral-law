module

public import SparseLaw.Agenda.Zero

@[expose] public section


/-! # Nonzero eigenvalues and the cycle packing number of the random matrix

L_n = `packing (Edge ω)` is the largest number of vertices of the random graph that are covered by disjoint directed
cycles, loops included. Two theorems relate it to the zero atom of the limiting eigenvalue law μ:

* `nonzero_count_le`: the matrix has at most L_n nonzero eigenvalues, for every n and every graph;
* `zero_fraction`: the fraction of zero eigenvalues converges to μ({0}) in probability.

Together they bound L_n/n from below by 1 - μ({0}) (`packing_lower`). An upper bound in probability would give
L_n/n → 1 - μ({0}) (`packing_tendsto`). It is an explicit hypothesis here and is proved in `Dimer/Main`. -/
noncomputable section
open MeasureTheory Filter Topology Finset
open SpectralEdge SpectralEdge.ModelEdge
namespace SparseLaw.Agenda

variable {d : ℝ} {n : ℕ} {μ : Measure ℂ} [IsProbabilityMeasure μ]

/-- **At most L_n eigenvalues are nonzero**, counted with algebraic multiplicity. -/
theorem nonzero_count_le (ω : Bernoulli.Ω n) : #{i | eig ω i ≠ 0} ≤ packing (Edge ω) := by
  have h := le_zeros ω
  have c := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun i => eig ω i = 0
  rw [card_univ, Fintype.card_fin] at c
  unfold zeros at h
  simp only [ne_eq]
  omega

/-- **The fraction of zero eigenvalues converges to μ({0})** in probability. -/
theorem zero_fraction (hd : 0 ≤ d) (hw : Weak d μ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (Bernoulli.law d n).real {ω | δ < |(#{i | eig ω i = 0} : ℝ)/n - μ.real {0}|}) atTop (𝓝 0) :=
  zeros_tendsto hd hw hδ

/-- The lower half of L_n/n → 1 - μ({0}). -/
theorem packing_lower (hd : 0 ≤ d) (hw : Weak d μ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (Bernoulli.law d n).real {ω | (packing (Edge ω) : ℝ)/n < 1 - μ.real {0} - δ}) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ (zero_fraction hd hw hδ)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine measureReal_mono fun ω h => ?_
  have h : (packing (Edge ω) : ℝ)/n < 1 - μ.real {0} - δ := h
  have z : (n:ℝ) ≤ zeros ω + packing (Edge ω) := by exact_mod_cast le_zeros ω
  have z' : 1 ≤ (zeros ω : ℝ)/n + (packing (Edge ω) : ℝ)/n := by rw [← add_div, one_le_div hn']; exact z
  change δ < |(zeros ω : ℝ)/n - μ.real {0}|
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- **L_n/n → 1 - μ({0})** in probability, given the upper bound for the packing number. -/
theorem packing_tendsto (hd : 0 ≤ d) (hw : Weak d μ)
    (upper : ∀ δ > 0, Tendsto (fun n => (Bernoulli.law d n).real {ω | 1 - μ.real {0} + δ < (packing (Edge ω) : ℝ)/n})
      atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (Bernoulli.law d n).real {ω | δ < |(packing (Edge ω) : ℝ)/n - (1 - μ.real {0})|}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_)
    (by simpa using (packing_lower hd hw hδ).add (upper δ hδ))
  refine (measureReal_mono fun ω h => ?_).trans (measureReal_union_le _ _)
  have h : δ < |(packing (Edge ω) : ℝ)/n - (1 - μ.real {0})| := h
  rcases lt_abs.1 h with h | h
  · exact .inr (show 1 - μ.real {0} + δ < (packing (Edge ω) : ℝ)/n by linarith)
  · exact .inl (show (packing (Edge ω) : ℝ)/n < 1 - μ.real {0} - δ by linarith)

end SparseLaw.Agenda
