module

public import SparseLaw.MessageLaw.Uniform
public import SparseLaw.MessageLaw.Budget
public import SparseLaw.MessageLaw.Inverse
public import SparseLaw.MessageLaw.Curvature

@[expose] public section


/-! # Interface of the tree comparison with the finite matrix -/

noncomputable section
namespace SparseLaw.MessageLaw
open MeasureTheory Stationary.Tree
open scoped NNReal

variable {n : ℕ} {d : ℝ≥0} {q v B r C ρ : ℝ} {k : ℕ}

/-- The two empirical laws are tested separately, using the same
positive-width reference and moment budget. -/
structure CloseTo (k : ℕ) (B r : ℝ) (L : ListParams n) (P : FiniteLaw) (X : Marks n) : Prop where
  close : disc (X.law L) P ≤ r
  budget : (X.law L).E (fun x => x^k) ≤ B

/-- The same weight and contraction factor work for every allowed list.
The solution estimate itself uses equality of the two means. -/
structure Stable (d : ℝ≥0) (q v : ℝ) (k : ℕ) (B r C ρ : ℝ) (L : ListParams n)
    (P : FiniteLaw) (w : ℝ → ℝ) : Prop where
  hq : 0 < q
  degree : L.d = (d:ℝ)
  width : L.v = v
  wt : ∀ t, 0 ≤ t → 1 ≤ w t ∧ w t ≤ C
  lip : ∀ x y, 0 ≤ x → 0 ≤ y → |w x - w y| ≤ C*|x-y|
  approx : |P.E id - Stationary.mean d q v| ≤ 1/n
  second : (∫ x, stationary d q v x ^ 2 ∂poisson d) ≤ C
  fourth : ∀ X Y, CloseTo k B r L P X → CloseTo k B r L P Y →
    ∀ t, 0 ≤ t → K₂ L.d q (X.input L) (Y.input L) w t ≤ ρ*w t
  solve : ∀ X Y, CloseTo k B r L P X → CloseTo k B r L P Y →
    (X.law L).E id = (Y.law L).E id →
    disc (X.law L) P + disc (Y.law L) P +
      |radial q (X.input L) (Y.input L) - Stationary.regularized d q v| ≤
        C * (err L q hq X Y + err L q hq Y X + 1/n)

end SparseLaw.MessageLaw
