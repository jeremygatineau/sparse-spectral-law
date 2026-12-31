module

public import SparseLaw.Slope.TaylorLawContinuous
public import SparseLaw.Slope.BoundedNodes

@[expose] public section


/-! # Scalar Taylor bounds on a relatively open inward interval

The same coefficient convention works in the interior and at the
one-sided endpoint. The interpolation segment stays in the interval. -/
open MeasureTheory Set Real Filter Topology Metric
noncomputable section
namespace SparseLaw.Slope.LogInsert.Nodes

def EdgeBounds (F : ℝ × ℝ → ℝ) := ∀ D : ℝ, 1 < D → ∀ n : ℕ,
  ∃ η > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ d ∈ Icc 1 D, BddSlopes C n (Icc 0 η) (fun x => F (d,x))

def coefficients (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (i : ℕ) :=
  (i.factorial : ℝ)⁻¹ * iteratedDerivWithin i (fun y => F (z.1,y)) (Ici 0) z.2

variable {I S : Set ℝ} {f : ℝ → ℝ} {C : ℝ} {r : ℕ}
def sidePoly (r : ℕ) (f : ℝ → ℝ) (x v : ℝ) :=
  ∑ i ∈ Finset.range (r+1), ((i.factorial : ℝ)⁻¹ * v^i) *
    iteratedDerivWithin i f (Ici 0) x

lemma side_zero (r : ℕ) (f : ℝ → ℝ) (x : ℝ) : sidePoly r f x 0 = f x := by
  simpa only [sidePoly,polyWithin,smul_eq_mul] using within_zero (Ici 0) r f x

lemma side_deriv (r : ℕ) (f : ℝ → ℝ) (x h : ℝ) :
    HasDerivAt (sidePoly (r+1) f x) (sidePoly r (derivWithin f (Ici 0)) x h) h := by
  exact within_deriv (Ici 0) r f x h

theorem side_remainder (h : RectSlopes C (r+1) I univ (fun x _ => f x)) (p : 0 ≤ C)
    (a : UniqueDiffOn ℝ I) (s : I ⊆ Ici 0) (o : ∀ y ∈ I, I ∈ 𝓝[Ici 0] y)
    (x v : ℝ) (m : ∀ t ∈ Icc (0:ℝ) 1, x+v*t ∈ I) :
    |f (x+v) - sidePoly r f x v| ≤ derivativeCost r*C * |v|^(r+1) := by
  simpa only [sidePoly,polyWithin,smul_eq_mul,Real.norm_eq_abs] using within_remainder h p a s o x v m

end SparseLaw.Slope.LogInsert.Nodes
