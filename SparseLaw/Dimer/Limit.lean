module

public import TestTransfer
public import NeighborhoodMass
public import RadialCDF
public import SparseLaw.Dimer.Local
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The mean number of matched pairs in the random graph

In the random graph with n vertices and mean degree d the neighborhood of a vertex converges to the directed
Poisson tree. The probability that a vertex i is matched to its partner is determined up to a small error by
this neighborhood. So the mean fraction of matched pairs converges to the mean `regular d r η` on the tree
(`mean_diag_tendsto`). This is the regularized radial distribution function of Coste and Zhu. -/
open MeasureTheory Filter Topology
open SpectralEdge SpectralEdge.TreeSpace SpectralEdge.Neighborhood
  SpectralEdge.LocalTests SpectralEdge.CouplingLimit
noncomputable section
namespace SparseLaw.Dimer

variable {d r η : ℝ}

/-- The fixed-depth neighborhoods as tests for the comparison with the tree. -/
private def tests (hd : 1 < d) (m n : ℕ) (i : Fin n) : Test (Bernoulli.law d n) (law d) where
  C := cylinder m
  E := finiteEvent m i
  meas := cylinder_meas m
  pos := cylinder_pos hd m
  sameC _ _ := cylinder_eq
  sameE _ _ := finiteEvent_eq i
  disjoint _ _ := finiteEvent_disjoint i

lemma diag_bounds {n : ℕ} (hr : 0 < r) (he : 0 < η) (ω : Bernoulli.Ω n) (i : Fin n) :
    0 ≤ diag (adj ω false) (r^2) η i ∧ diag (adj ω false) (r^2) η i ≤ 1 := by
  have hA := adj_nonneg ω false
  have hu := pairs_nonneg (η := η) hA (sq_nonneg r)
  have z (R C) := pos (R := R) (C := C) hu
  refine ⟨div_nonneg (mul_nonneg (by positivity) (z _ _).le) (z _ _).le, (div_le_one (z _ _)).2 ?_⟩
  -- the pair (i,i) is one of the terms of the expansion of row i
  rw [expand_row (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have a : r^2/η^2 ≤ pairs (adj ω false) (r^2) η i i := by
    rw [pairs, ite_eq_left rfl]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (hA i i)) (sq_nonneg η)
  have b := mul_le_mul_of_nonneg_right a (z (Finset.univ.erase i) (Finset.univ.erase i)).le
  have c := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ.erase i) =>
    mul_nonneg (hu i j) (z (Finset.univ.erase i) (Finset.univ.erase j)).le
  linarith [(z (Finset.univ.erase i) Finset.univ).le]

/-- **The mean fraction of matched pairs converges to the mean on the tree.** -/
theorem mean_diag_tendsto (hd : 1 < d) (hr : 0 < r) (he : 0 < η) :
    Tendsto (fun n => ∫ ω, (∑ i, diag (adj ω false) (r^2) η i)/n ∂Bernoulli.law d n) atTop
      (𝓝 (regular d r η)) := by
  have cap (m τ) : Tendsto (fun n => (tests hd m (n+1) 0).mass τ) atTop (𝓝 1) := by
    have hp := cylinder_pos hd m τ
    have l := event_limit (zero_lt_one.trans hd).le m τ (fun _ => 0)
    have h := l.div (tendsto_const_nhds.max l) (by rw [max_self]; exact hp.ne')
    rwa [max_self, div_self hp.ne'] at h
  have rb (τ) : |rootPair r η τ| ≤ 1 := by
    have p (b) : 0 < branchSum η (limit r η) b τ :=
      he.trans_le (branchSum_lower (fun w => (limit_bounds hr he w).1) η b τ)
    rw [rootPair, abs_of_pos (Star.pair_pos hr (p _) (p _))]
    exact (Star.pair_lt hr (p _) (p _)).le
  refine transfer (tests hd) (fun m n i j => ?_) cap
      (X := fun n i ω => diag (adj ω false) (r^2) η i) zero_le_one
    (fun n i ω => ?_) rb
        ((integrable_const (1:ℝ)).mono' (rootPair_meas r η).aestronglyMeasurable (.of_forall rb))
    (e := fun m τ => |pairBound r η m false τ - rootPair r η τ| + |pairBound r η m true τ - rootPair r η τ|)
    (fun m => (((pairBound_meas r η m _).sub (rootPair_meas r η)).norm).add
      ((pairBound_meas r η m _).sub (rootPair_meas r η)).norm) ?_ ?_
  · funext τ
    simp only [Test.mass, Test.den, tests, mass_eq]
  · rw [abs_of_nonneg (diag_bounds hr he ω i).1]
    exact (diag_bounds hr he ω i).2
  · filter_upwards [pairBound_tendsto hd hr he false, pairBound_tendsto hd hr he true] with τ a b
    simpa using (a.sub_const (rootPair r η τ)).abs.add (b.sub_const (rootPair r η τ)).abs
  · intro m n i τ ω h
    obtain ⟨l, h, -⟩ := (show ω ∈ finiteEvent m i τ from h)
    obtain ⟨a, b⟩ := diag_mem hr he h
    have := neg_abs_le (pairBound r η m false τ - rootPair r η τ)
    have := le_abs_self (pairBound r η m true τ - rootPair r η τ)
    change |_ - rootPair r η τ| ≤ _
    exact abs_le.2 ⟨by linarith [abs_nonneg (pairBound r η m true τ - rootPair r η τ)],
      by linarith [abs_nonneg (pairBound r η m false τ - rootPair r η τ)]⟩

end SparseLaw.Dimer
