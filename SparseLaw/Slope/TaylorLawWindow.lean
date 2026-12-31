module

public import SparseLaw.Slope.TaylorLawSeries
public import SparseLaw.Slope.TaylorLawPositive

@[expose] public section


/-! # Uniform expansions of the actual spectral tail

On positive inward coordinates no boundary estimate is needed. The
same coefficients work up to the sides given the one-sided bounds.
-/
open MeasureTheory Set Real Filter Topology Metric
open scoped NNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Nodes
open Survival Slightly SpectralEdge RadialTaylor

variable {F : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {r : ℕ} {K : Set (ℝ × ℝ)}

lemma inside_jet (f : ℝ → ℝ) (r : ℕ) {x : ℝ} (p : 0 < x) :
    iteratedDerivWithin r f (Ici 0) x = iteratedDeriv r f x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    have e : iteratedDerivWithin r f (Ici 0) =ᶠ[𝓝 x] iteratedDeriv r f :=
      (lt_mem_nhds p : Ioi 0 ∈ 𝓝 x).mono fun y h => ih h
    rw [iteratedDerivWithin_succ,derivWithin_of_mem_nhds (Ici_mem_nhds p),iteratedDeriv_succ]
    exact e.deriv_eq

lemma compact_error (h : ∀ z ∈ K, LocalBound F r z)
    (c : IsCompact K) (p : K ⊆ window) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ y ∈ K, ∀ t : ℝ, |t| < δ → move y t ∈ window →
      error F r y t ≤ C * |t|^(r+1) := by
  by_contra! bad
  have m (n : ℕ) := bad (1/(n+1:ℝ)) n (by positivity) (by positivity)
  choose y a t b u j using m
  obtain ⟨z,v,φ,i,l⟩ := c.tendsto_subseq a
  obtain ⟨δ,C,q,_,w⟩ := h z v
  have L := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp i.tendsto_atTop
  obtain ⟨k,d,g,e⟩ := ((l.eventually (ball_mem_nhds z q)).and
    ((L.eventually (gt_mem_nhds q)).and
      ((tendsto_natCast_atTop_atTop.comp i.tendsto_atTop).eventually (eventually_ge_atTop C)))).exists
  exact (j (φ k)).not_ge ((w _ (p (a _)) d _ ((b _).trans g) (u _)).trans
    (mul_le_mul_of_nonneg_right e (by positivity)))

variable {μ : ℝ≥0 → Measure ℂ} [∀ d, IsProbabilityMeasure (μ d)]
  (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d))
include hμ

theorem positive_coefficients (r : ℕ) :
    ContinuousOn (fun z => coefficients (radialWindow μ) z r) interiorWindow := by
  refine ((continuousOn_const (c := (r.factorial : ℝ)⁻¹)).mul (positive_joint hμ r)).congr ?_
  intro z p
  simp only [coefficients,inside_jet _ _ p.2.1,Pi.mul_apply]

theorem positive_expansion (r : ℕ) (c : IsCompact K) (p : K ⊆ interiorWindow) :
    (∀ i : ℕ, ∃ M : ℝ, ∀ y ∈ K, |coefficients (radialWindow μ) y i| ≤ M) ∧
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ y ∈ K, ∀ t : ℝ, |t| < δ → move y t ∈ window →
      error (radialWindow μ) r y t ≤ C * |t|^(r+1) := by
  refine ⟨fun i => c.exists_bound_of_continuousOn ((positive_coefficients hμ i).mono p),?_⟩
  exact compact_error (fun z h => (positive_nodes hμ).local_bound (p h) r) c
    (fun z h => ⟨(p h).1,(p h).2.1.le,(p h).2.2⟩)

theorem window_series (b : EdgeBounds (radialWindow μ)) :
    Expansions (radialWindow μ) (coefficients (radialWindow μ)) :=
  series (window_value hμ) (positive_nodes hμ) b

theorem window_expansion (b : EdgeBounds (radialWindow μ)) (r : ℕ)
    (c : IsCompact K) (p : K ⊆ window) :
    (∀ i : ℕ, ∃ M : ℝ, ∀ y ∈ K, |coefficients (radialWindow μ) y i| ≤ M) ∧
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ y ∈ K, ∀ t : ℝ, |t| < δ → move y t ∈ window →
      error (radialWindow μ) r y t ≤ C * |t|^(r+1) := by
  refine ⟨fun i => c.exists_bound_of_continuousOn
    (((window_series hμ b).continuous i).mono p),compact_error ?_ c p⟩
  intro z m
  rcases (p m).2.1.eq_or_lt with e|e
  · exact b.local_bound (p m) e.symm r
  exact (positive_nodes hμ).local_bound ⟨(p m).1,e,(p m).2.2⟩ r

end SparseLaw.Slope.LogInsert.Nodes
