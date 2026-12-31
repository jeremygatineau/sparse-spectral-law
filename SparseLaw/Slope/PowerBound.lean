module

public import SparseLaw.Slope.PowerOperator

@[expose] public section


/-! # Bounds for the higher powers and the constants of the inverse -/
open MeasureTheory Set Filter Topology Real
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Branch
variable {Ω : Type} [MeasurableSpace Ω] (P : Branch Ω)
  {j : ℕ} {δ D : ℝ} {w : Test}

lemma power_le (p : 2 ≤ j) (f : Test) {R : ℝ}
    (r : ∀ v, |f v| ≤ R*w v) (u : ℝ) :
    |P.T j f u| ≤ R*P.J w u := by
  apply abs_integral_le_integral_abs.trans
  rw [J,← integral_const_mul]
  refine integral_mono_ae (P.power_int _ f _).abs ((P.J_int _ _).const_mul _) ?_
  filter_upwards [P.regular] with z h
  simp only [power,abs_mul,abs_pow]
  have b : |P.c u z|^j ≤ P.c u z ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_of_le_one (abs_nonneg _) (h.2 u).2.2.1 p
  rw [mul_left_comm R]
  exact mul_le_mul b (r _) (abs_nonneg _) (sq_nonneg _)

variable {P}

namespace Powers
variable {B : ℝ} (h : P.Powers 1 B) (d : P.mass ≤ D)

include h d in
lemma lower_bound (p : 1 ≤ j) (f : Test) (u : ℝ) :
    |P.lowerTerm j f u| ≤ B*D*‖f‖ := by
  refine (P.estimate (h.lower_int p f u) (b := B*‖f‖) ?_).trans ?_
  · filter_upwards [h.jets j p] with z a
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (a.prime.val u) (f.norm_coe_le_norm _) (abs_nonneg _) h.pos
  exact (mul_le_mul_of_nonneg_right d (mul_nonneg h.pos (norm_nonneg _))).trans_eq (by ring)

def firstCost (w : Test) (δ B D : ℝ) :=
  let a := ‖w‖/δ
  a + (1+B*D*a)*a

end Powers

def cost (w : Test) (δ B D E : ℝ) : ℕ → ℝ
  | 0 => max E (Powers.firstCost w δ B D)
  | n+1 =>
    let L := cost w δ B D E n
    L*(1 + actionCost (n+1) B D*L)

lemma cost_pos {B D E : ℝ} (e : 0 < E) (b : 0 ≤ B) (d : 0 ≤ D) (n : ℕ) :
    0 < cost w δ B D E n := by
  induction n with
  | zero => exact e.trans_le (le_max_left _ _)
  | succ n ih =>
    rw [cost]
    have t := actionCost_nn (n+1) b d
    positivity

end SparseLaw.Slope.LogInsert.Branch
