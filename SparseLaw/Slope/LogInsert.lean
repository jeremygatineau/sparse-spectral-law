module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section


/-! # A distinguished input on the log scale

The pointwise calculations. S and U omit the distinguished
input. In the harmonic calculation the extra independent output has already
been multiplied by the length factor to form the fresh mark z.
-/
open Real Finset
noncomputable section
namespace SparseLaw.Slope.LogInsert

def V (d S t : ℝ) := S + t/d
def Q (d q δ S U t : ℝ) := q + δ*U*V d S t
def A (d q δ S U t : ℝ) := V d S t / Q d q δ S U t
def B (d q δ S U t : ℝ) := U / Q d q δ S U t
def same (d q δ S U t : ℝ) := q*t / (d*V d S t*Q d q δ S U t)
def cross (d q δ S U t : ℝ) := δ*t*U / (d*Q d q δ S U t)

variable {d q δ S U t : ℝ} (hd : 0 < d) (hq : 0 < q) (hδ : 0 ≤ δ)
  (hs : 0 ≤ S) (hu : 0 ≤ U)

include hd hq hδ hs hu in
theorem weights (ht : 0 < t) :
    0 < same d q δ S U t ∧ 0 ≤ cross d q δ S U t ∧
    same d q δ S U t + cross d q δ S U t = t/(d*V d S t) ∧ t/(d*V d S t) ≤ 1 := by
  unfold same cross Q V
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · field_simp
  · rw [div_le_one (by positivity)]
    linarith [mul_nonneg hd.le hs, mul_div_cancel₀ t hd.ne']

include hd hq hδ hs hu in
theorem log_derivatives (u : ℝ) {C : ℝ} (hC : 0 < C) :
    HasDerivAt (fun v => log (C*A d q δ S U (exp v))) (same d q δ S U (exp u)) u ∧
    HasDerivAt (fun v => log (C*B d q δ S U (exp v))) (-cross d q δ S U (exp u)) u ∧
    HasDerivAt (fun v => q/Q d q δ S U (exp v))
      (-cross d q δ S U (exp u)*(q/Q d q δ S U (exp u))) u := by
  have dv : HasDerivAt (fun v => V d S (exp v)) (exp u/d) u :=
    ((Real.hasDerivAt_exp u).div_const d).const_add S
  have dq : HasDerivAt (fun v => Q d q δ S U (exp v)) (δ*U*(exp u/d)) u :=
    (dv.const_mul (δ*U)).const_add q
  have v0 : 0 < V d S (exp u) := by unfold V; positivity
  have q0 : 0 < Q d q δ S U (exp u) := by unfold Q; positivity
  refine ⟨?_, ?_, ?_⟩
  · refine (((dv.div dq q0.ne').const_mul C).log ((mul_pos hC (div_pos v0 q0)).ne')).congr_deriv ?_
    simp only [Pi.div_apply, same, Q]
    field_simp
    ring
  · rcases hu.eq_or_lt with rfl | hp
    · simpa [B, cross] using hasDerivAt_const u (log (0:ℝ))
    refine ((((hasDerivAt_const u U).div dq q0.ne').const_mul C).log ((mul_pos hC (div_pos hp q0)).ne')).congr_deriv ?_
    simp only [Pi.div_apply, cross]
    field_simp
    ring
  · refine ((hasDerivAt_const u q).div dq q0.ne').congr_deriv ?_
    simp only [cross]
    field_simp
    ring

/-- Kernel in the positive harmonic function. -/
def kernel (d t z : ℝ) := t*z/(1+t*z/d)^2

include hd hq hs hu in
theorem harmonic_terms (ht : 0 < t) {z : ℝ} (hz : 0 ≤ z) :
    same d q 1 S U t * kernel d (A d q 1 S U t) z =
      t*q*z/(d*(q+(U+z/d)*V d S t)^2) ∧
    cross d q 1 S U t * kernel d (B d q 1 S U t) z =
      t*U^2*z/(d*(q+U*(V d S t+z/d))^2) := by
  have v0 : 0 < V d S t := by unfold V; positivity
  unfold kernel same cross A B Q
  constructor <;> field_simp <;> ring

include hd hq hs hu in
/-- Undo deletion after restoring the lists. The scalar sums S and U now
include all marks, and only the distinguished input t is still missing. -/
theorem harmonic_lists (ht : 0 < t) {ι κ : Type} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (y : κ → ℝ) (sx : (∑ i, x i)/d = S) (sy : (∑ i, y i)/d = U) :
    (∑ i, t*q*y i/(d*(q+U*V d S t)^2)) +
    (∑ i, t*U^2*x i/(d*(q+U*V d S t)^2)) = kernel d t (U/(q+U*S)) := by
  rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum,
    (div_eq_iff hd.ne').mp sx, (div_eq_iff hd.ne').mp sy]
  unfold kernel V
  field_simp
  ring

include hd hq hs in
/-- Squaring the weights loses strictly on a positive opposite input. -/
theorem squared_strict (ht : 0 < t) (hU : 0 < U) {H H' : ℝ} (h : 0 ≤ H) (h' : 0 < H') :
    same d q 1 S U t ^ 2 * H + cross d q 1 S U t ^ 2 * H' <
    same d q 1 S U t * H + cross d q 1 S U t * H' := by
  obtain ⟨a,b,e,c⟩ := weights hd hq zero_le_one hs hU.le ht
  have b' : 0 < cross d q 1 S U t := by unfold cross Q V; positivity
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by nlinarith : same d q 1 S U t ^ 2 ≤ same d q 1 S U t) h)
    (mul_lt_mul_of_pos_right (by nlinarith) h')

end SparseLaw.Slope.LogInsert
