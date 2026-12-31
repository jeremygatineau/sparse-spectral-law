module

public import SparseLaw.MessageLaw.Round
public import SparseLaw.MessageLaw.Neighborhood

@[expose] public section


/-! # Rounded positive-width stationary laws -/

noncomputable section
namespace SparseLaw.MessageLaw
open MeasureTheory Stationary Stationary.Tree
open scoped NNReal

variable {n : ℕ} {d : ℝ≥0} {q v : ℝ}

/-- Uniform mesh `1/n` on the range of the true message. The choice of
rounding function will not affect the estimates. -/
structure Rounded (d : ℝ≥0) (q v : ℝ) (n : ℕ) where
  P : FiniteLaw
  r : ℝ → ℝ
  meas : Measurable r
  finite : (Set.range r).Finite
  nn : ∀ x, 0 ≤ r x
  error : ∀ᵐ w ∂poisson d, r (stationary d q v w) ≤ stationary d q v w ∧
    stationary d q v w ≤ r (stationary d q v w) + 1/n
  eval : ∀ f : ℝ → ℝ, (∫ w, f (r (stationary d q v w)) ∂poisson d) = P.E f
  moment : ∀ k : ℕ, P.E (fun x => x^k) ≤ ∫ w, stationary d q v w ^ k ∂poisson d

theorem rounded_exists (hd : 0 < (d:ℝ)) (hq : 0 < q) (hv : 0 < v) (hn : 0 < n) :
    Nonempty (Rounded d q v n) := by
  obtain ⟨P,r,hr,fr,nr,er,e,m⟩ := stationary_round hd hq hv
    (show 0 < 1/(n:ℝ) by positivity)
  exact ⟨P,r,hr,fr,nr,er,e,m⟩

end SparseLaw.MessageLaw
