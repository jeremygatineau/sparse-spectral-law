module

public import SparseLaw.Slope.CommonStep

@[expose] public section


/-! # One step of the comparison between normalized actions -/
noncomputable section
namespace SparseLaw.Slope
open MessageLaw
open scoped NNReal

variable {d : ℝ≥0} {l u : ℝ} {B : Box d l u}
  {q t r v w A K δ : ℝ} {R₀ : FiniteLaw}

namespace Costs
variable (D : Costs B)

def err := 2 + 4*D.P + 2*D.V

lemma err_pos : 0 < D.err := by unfold err; linarith [D.hp,D.hv]

/-- Each individual error is at most δ. Compare the two explicit
prices on the same, possibly much longer, interval. -/
private lemma pair {a b x y k e : ℝ} {f g : ℝ → ℝ}
    (hc : l ≤ q) (ht : l ≤ t) (hr : l ≤ r)
    (nt : t ≠ q) (nr : r ≠ q)
    (et : |t-q| ≤ δ) (er : |r-q| ≤ δ)
    (hk : 0 < k) (he : 0 < e) (le : δ ≤ Real.sqrt e)
    (hf : Taylor l q D.P f) (hg : Taylor l q D.P g)
    (val : ∀ p : ℝ, l ≤ p → |f p - g p| ≤ D.V*e)
    (ax : |a - sec q t f - k*x| ≤ δ) (by' : |b - sec q r g - k*y| ≤ δ) :
    |a-b| ≤ D.err*Real.sqrt e + k*|x-y| := by
  have h := hf.common (zero_le_one.trans D.hp) hg hc ht hr nt nr et er he le val
  have j := mul_le_mul_of_nonneg_left (le_abs_self (x-y)) hk.le
  have i := mul_le_mul_of_nonneg_left (neg_le_abs (x-y)) hk.le
  unfold err
  rw [abs_le] at ax by' h ⊢
  constructor <;> linarith only [ax,by',h,j,i,le]

lemma sqrt_bound {E : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (he : 0 ≤ E) :
    δ ≤ Real.sqrt (E+δ) :=
  Real.le_sqrt_of_sq_le (by nlinarith only [he,mul_le_mul_of_nonneg_right hu hd.le])

/-- The next value error grows by a bounded factor. The next action
error appears with the strict contraction factor ρ. -/
theorem step (hd : 0 < δ) (hu : δ ≤ 1)
    (X : State B q t v A K δ R₀) (Y : State B q r w A K δ R₀)
    {J I : Jet} (hj : X.ball.Has J) (hi : Y.ball.Has I) {E : ℝ}
    (he : 0 ≤ E) (e : Values E J I) :
    ∃ J' I' : Jet, X.ball.Has J' ∧ Y.ball.Has I' ∧
      Values (D.V/B.ρ*(E+δ)) J' I' ∧
      |X.rate J - Y.rate I| ≤ D.err*Real.sqrt (E+δ) + B.ρ*|X.rate J' - Y.rate I'| := by
  obtain ⟨S,U,s,u,j,a⟩ := X.step J hj
  obtain ⟨T,W,z,m,i,b⟩ := Y.step I hi
  have hj' := X.ball.bound hj
  have hi' := Y.ball.bound hi
  have n := (D.compare X.ql s u z m hj' hi' he e).1
  refine ⟨_,_,j,i,n.scale B.ρp (le_of_eq ?_),?_⟩
  · field_simp [B.ρp.ne']
  · exact D.pair X.ql X.tl Y.tl X.ne Y.ne X.gap Y.gap B.ρp (add_pos_of_nonneg_of_pos he hd)
      (sqrt_bound hd hu he)
      (D.taylor X.ql hj' X.near.1).1 (D.taylor X.ql hi' Y.near.1).1
      (fun p hp => (D.compare hp X.near X.near Y.near Y.near hj' hi' he e).2.2.1) a b

theorem start (hd : 0 < δ) (hu : δ ≤ 1) (hk : 0 < K)
    (X : State B q t v A K δ R₀) (Y : State B q r w A K δ R₀) :
    ∃ J I : Jet, X.ball.Has J ∧ Y.ball.Has I ∧ Values (D.V/K*δ) J I ∧
      |radialSec d q t v - radialSec d q r w| ≤ D.err*Real.sqrt δ + K*|X.rate J - Y.rate I| := by
  obtain ⟨S,U,s,u,j,a⟩ := X.start
  obtain ⟨T,W,z,m,i,b⟩ := Y.start
  have B0 := X.ball.bound X.ball.env.zero
  have nil : Values 0 (Jet.const 0) (Jet.const 0) := fun x _ => by simp
  have n := (D.compare X.ql s u z m B0 B0 le_rfl nil).2.1
  have sq : δ ≤ Real.sqrt δ := by simpa using sqrt_bound hd hu (le_refl (0:ℝ))
  refine ⟨_,_,j,i,n.scale hk (le_of_eq ?_),?_⟩
  · rw [zero_add]; field_simp
  · refine D.pair X.ql X.tl Y.tl X.ne Y.ne X.gap Y.gap hk hd sq
      (D.taylor X.ql B0 X.near.1).2 (D.taylor X.ql B0 Y.near.1).2 ?_ a b
    intro p hp
    simpa only [zero_add] using
      (D.compare hp X.near X.near Y.near Y.near B0 B0 le_rfl nil).2.2.2

end Costs
end SparseLaw.Slope
