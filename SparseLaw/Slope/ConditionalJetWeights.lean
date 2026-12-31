module

public import SparseLaw.Slightly.SurvivalBounds
public import SparseLaw.Tree.SumMoments

@[expose] public section


/-! # The weighted contraction on survival

The weight and the margin are chosen before the degree, the width and
the centered input. The coefficient of the pure power is kept separate
from the count moments throughout.
-/
open Finset Set MeasureTheory ProbabilityTheory
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet
open AmplitudeEdge

def weighted (θ : ℝ) (n : ℕ) (x : ℕ → ℝ) :=
  ∑ j ∈ range (n+1), θ^j * x (2*j+2)

theorem contraction {D : ℝ} (hD : 1 < D) (n : ℕ) (M : ℕ → ℝ) (hM : ∀ j, 0 ≤ M j) :
    ∃ θ τ : ℝ, 0 < θ ∧ 0 < τ ∧ 0 < 1-2*τ ∧
    ∀ {d s w : ℝ}, 1 < d → d ≤ D → 0 < s → s = 1 - Real.exp (-(d*s)) →
      w ∈ Icc 0 (1/(8*D)) → ∀ (x y : ℕ → ℝ), (∀ j, 0 ≤ x j) → x 0 = 0 →
      (∀ j ≤ n, y (2*j+2)^(2*j+2) ≤ purePower (2*j+2) d s w * x (2*j+2)^(2*j+2) +
        (M j * x (2*j))^(2*j+2)) →
      weighted θ n y ≤ (1-2*τ) * weighted θ n x := by
  let B := 8*D/(8*D+1)
  have D0 := zero_lt_one.trans hD
  have B0 : 0 < B := by unfold B; positivity
  have B1 : B < 1 := by unfold B; rw [div_lt_one (by positivity)]; linarith
  let b := B ^ (((2*n+2 : ℕ) : ℝ)⁻¹)
  have b0 : 0 < b := by unfold b; positivity
  have be : b^(2*n+2) = B := Real.rpow_inv_natCast_pow B0.le (by omega)
  have b1 : b < 1 := by
    by_contra! h
    exact B1.not_ge ((one_le_pow₀ h (n := 2*n+2)).trans_eq be)
  let τ := (1-b)/3
  let A := ∑ j ∈ range (n+1), M j
  have A0 : 0 ≤ A := sum_nonneg fun j _ => hM j
  let θ := τ/(A+1)
  have t : 0 < τ := by unfold τ; linarith
  have p : 0 < θ := by unfold θ; positivity
  have small : A*θ ≤ τ := by
    unfold θ
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨θ,τ,p,t,by unfold τ; linarith,?_⟩
  intro d s w hd h hs eq hw x y hx hz step
  have N : 0 ≤ weighted θ n x := sum_nonneg fun j _ => mul_nonneg (by positivity) (hx _)
  have lower (j : ℕ) (hj : j ∈ range (n+1)) :
      θ^j*x (2*j) ≤ θ*weighted θ n x := by
    cases j with
    | zero => simpa [hz] using mul_nonneg p.le N
    | succ j =>
      rw [pow_succ',mul_assoc,Nat.mul_succ]
      apply mul_le_mul_of_nonneg_left _ p.le
      exact single_le_sum (f := fun i => θ^i*x (2*i+2))
        (fun i _ => mul_nonneg (by positivity) (hx _))
        (mem_range.mpr (by have := mem_range.mp hj; omega))
  calc
    weighted θ n y ≤ ∑ j ∈ range (n+1), (b*(θ^j*x (2*j+2)) + M j*(θ*weighted θ n x)) := by
      apply sum_le_sum
      intro j hj
      have jn := Nat.lt_succ_iff.mp (mem_range.mp hj)
      obtain ⟨_,u,v,_⟩ := purePower_bound hd h hs eq hw (by omega : 2 ≤ 2*j+2)
      have a : purePower (2*j+2) d s w ≤ b^(2*j+2) :=
        (u.trans v).trans (be.symm.le.trans
          (pow_le_pow_of_le_one b0.le b1.le (by omega)))
      have m := hM j
      have z := hx (2*j+2)
      have z' := hx (2*j)
      have root : y (2*j+2) ≤ b*x (2*j+2) + M j*x (2*j) := by
        refine le_of_pow_le_pow_left₀ (by omega : 2*j+2 ≠ 0) (by positivity)
          ((step j jn).trans (le_trans ?_ (pow_add_pow_le (by positivity) (by positivity) (by omega))))
        rw [mul_pow b]
        exact add_le_add (mul_le_mul_of_nonneg_right a (by positivity)) le_rfl
      linarith only [mul_le_mul_of_nonneg_left root (pow_pos p j).le,
        mul_le_mul_of_nonneg_left (lower j hj) m]
    _ = (b+A*θ)*weighted θ n x := by
      rw [sum_add_distrib,← mul_sum,← sum_mul]
      unfold weighted A
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold τ at *; linarith) N

end SparseLaw.Slightly.ConditionalJet
