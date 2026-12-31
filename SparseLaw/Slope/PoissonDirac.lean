module

public import SparseLaw.Slope.PoissonResidualChange

@[expose] public section


/-! # The reference contrast controls the oscillation of the unbounded test -/
open MeasureTheory Set Real Filter Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Weak Slightly

def jump (x : ℝ) : LogPair :=
  ⟨Measure.dirac 0,Measure.dirac x,inferInstance,inferInstance,
    integrable_dirac (by simp),integrable_dirac (by simp)⟩

lemma jump_bound (x : ℝ) : ‖(jump x).delta 0‖ ≤ |x| := by
  simp only [jump,LogPair.delta,centre,integral_dirac]
  simpa using (norm_sub_le _ _).trans (add_le_add (point_norm 0 x) (point_norm 0 0))

variable {d : ℝ≥0} {r B q y : ℝ} {k n : ℕ}
    (f : UnitTest n) (ps : List Slot) (h : 1 < (d:ℝ)) (p : 0 < q) (b : 0 < B)
    (i : 0 < r) (j : r < 1) (a : Inward.interior d B q y)
include h p b i j a

theorem log_osc (t : k+ranks (positions ps)+2 ≤ n+2) :
    ∃ g, Oscillation d (averageRead f ps d r k y) g := by
  let C := ∫ s, lengthBound n k d B q r s ps ∂expo
  have cp : 0 ≤ C := by
    apply integral_nonneg
    intro s
    have w : 0 ≤ logCost (n+1) d B q r s := by
      unfold logCost lengthCost
      have := ratio_nn zero_le_one (n+1)
      have := ratio_nn (by positivity : 0 ≤ (2:ℝ)^(n+1+1)) (n+1)
      positivity
    have := chain_nn (M := logCost (n+1) d B q r s) (n+1)
    have := norms_nn (positions ps)
    unfold lengthBound
    dsimp only
    positivity
  refine ⟨fun x => C*|x|,zero_lt_one.trans h,average_meas f ps h p b a (by omega),
    fun P => P.moment.abs.const_mul _,fun z u v side x => ?_⟩
  let w : Slot := (side,jump x,0)
  have c := addMark_nn (zero_lt_one.trans h) u v side
  have l (x : ℝ) := at_length_int f ps h p b i j a (c x).1 (c x).2
    (by omega : k+ranks (positions ps) ≤ n+2)
  have e : averageRead f ps d r k y (addMark d side z x) -
      averageRead f ps d r k y (addMark d side z 0) =
      averageRead f (w::ps) d r k y z := by
    unfold averageRead
    rw [← integral_sub (l x) (l 0)]
    simp only [w,applySlots,LogPair.applyDiff,jump,integral_dirac]
  rw [e]
  have t' : k+ranks (positions (w::ps)) = k+ranks (positions ps)+2 := by
    rw [Family.order_cons]
    simp only [w]
    omega
  refine (average_bound f _ h p b i j a (by omega) (by omega) u v).trans ?_
  have m (s : ℝ) : lengthBound n k d B q r s (w::ps) =
      lengthBound n k d B q r s ps * ‖(jump x).delta 0‖ := by
    simp only [lengthBound,size_eq,List.map_cons,size,List.prod_cons,w]
    ring
  simp_rw [m]
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_left (jump_bound x) cp

end SparseLaw.Slope.LogInsert.Inward
