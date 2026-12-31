module

public import SparseLaw.Flow.AtomLog

@[expose] public section


/-! # Integrability at a root

The diagonal, the monomer and the degree are integrable, and leaving all mass on
the diagonal is a flow. -/
open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal
noncomputable section
namespace SparseLaw.Flow
open Stationary Stationary.Tree
variable {d : ℝ≥0} {q η : ℝ} {x : Env → ℝ} {s : Star → ℝ} {f : Edge → ℝ}

/-- The weighted sum of an edge test on one incident list. -/
def weighted (w : Star) (f : ℕ → ℝ) (g : Edge → ℝ) :=
  ∑ i ∈ range w.1.1, f i * g (cut w i)

lemma Solution.int_diag (S : Solution d q η x) : Integrable (diag d q η x) (roots d) :=
  unit_int (measurable_diag S.meas) (S.diag_mem.mono fun _ h => ⟨h.1.le,h.2⟩)

lemma Solution.monomer (S : Solution d q η x) (he : 0 < η) :
    ∀ᵐ w ∂roots d, η * full d q η x w ∈ Set.Icc (0:ℝ) 1 := by
  filter_upwards [S.full_pos he, S.budget, S.diag_mem, ae_cut S.occ_mem] with w h E r k
  have g : 0 ≤ incident (occ d x) w := sum_nonneg fun i hi => (k i hi).1
  exact ⟨(mul_pos he h).le, by linarith [r.1]⟩

lemma degree_mean (d : ℝ≥0) :
    Integrable (fun w : Star => (w.1.1 : ℝ)) (roots d) ∧
    (∫ w, (w.1.1 : ℝ) ∂roots d) = d := by
  rw [show (fun w : Star => (w.1.1:ℝ)) = incident (fun _ => (1:ℝ)) by funext w; simp [incident]]
  simpa only [integral_const,probReal_univ,one_smul,mul_one] using
    integral_incident (f := fun _ => (1:ℝ)) (d := d)
      measurable_const (integrable_const _)

lemma diagonal_flow (d : ℝ≥0) : IsFlow d (fun _ => 1) (fun _ => 0) := by
  exact ⟨measurable_const, measurable_const, by simp, by simp, by simp [incident],
    by simp [incident]⟩

end SparseLaw.Flow
