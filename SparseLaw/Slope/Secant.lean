module

public import SparseLaw.Slope.Box
public import SparseLaw.Slope.Price

@[expose] public section


/-! # Finite equations for a radial secant

`State` records the secant of the mark law, tested against one jet
at a time. The other price argument in the updated law is frozen.
Both lists selected by the mean value theorem may depend on the jet. -/
noncomputable section
namespace SparseLaw.Slope
open MessageLaw
open scoped NNReal

def sec (q t : ℝ) (f : ℝ → ℝ) := (f t - f q) / (t-q)

def radialSec (d : ℝ≥0) (q t v : ℝ) :=
  sec q t (fun p => Stationary.regularized d p v)

def Close (C δ : ℝ) (R₀ S : FiniteLaw) : Prop :=
  S.E (fun x => x^4) ≤ C ∧ disc R₀ S ≤ δ

variable {d : ℝ≥0} {l u : ℝ}

structure State (B : Box d l u) (q t v A K δ : ℝ) (R₀ : FiniteLaw) where
  ql : l ≤ q
  tl : l ≤ t
  ne : t ≠ q
  gap : |t-q| ≤ δ
  ball : Ball B.lo B.hi
  R : FiniteLaw
  near : Close B.C δ R₀ R
  rate : Jet → ℝ
  bound : ∀ J : Jet, ball.Has J → |rate J| ≤ A
  step : ∀ J : Jet, ball.Has J → ∃ S U : FiniteLaw, Close B.C δ R₀ S ∧ Close B.C δ R₀ U ∧
    let I := (H d q B.dp (B.lp.trans_le ql) S U J).scale B.ρ⁻¹
    ball.Has I ∧ |rate J - sec q t (priceMap J R) - B.ρ * rate I| ≤ δ
  start : ∃ S U : FiniteLaw, Close B.C δ R₀ S ∧ Close B.C δ R₀ U ∧
    let I := (fluxJet d q B.dp (B.lp.trans_le ql) S U).scale K⁻¹
    ball.Has I ∧ |radialSec d q t v - sec q t (fun p => radial p R R) - K * rate I| ≤ δ

/-- Two lists, possibly at different widths, near one common reference. -/
lemma Close.dist {C δ : ℝ} {R₀ S U : FiniteLaw}
    (h : Close C δ R₀ S) (k : Close C δ R₀ U) : disc S U ≤ 2*δ := by
  exact (disc_triangle _ R₀ _).trans (by rw [disc_comm S R₀]; linarith [h.2,k.2])

lemma Close.sq {C δ : ℝ} {R₀ S : FiniteLaw} (h : Close C δ R₀ S) :
    S.E (fun x => x^2) ≤ 1+C :=
  lower_moment (by decide : 2 ≤ 4) h.1

end SparseLaw.Slope
