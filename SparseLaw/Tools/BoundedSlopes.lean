module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section


/-! Bounded difference quotients imply smoothness.

For a point x in A let `slope c x` be the difference quotient y ↦ (c y - c x)/(y - x). Iterated at
distinct points of A this gives the divided differences of c. If all of them up to order k + 1 are
bounded, then c is C^k on A (`BddSlopes.contDiffOn`). So smoothness can be proved by estimates alone,
without the construction of a derivative.

The first derivative exists because `slope c x` is Lipschitz, with the second quotients as constant.
The derivative c' loses one order (`BddSlopes.deriv`), by induction on k: the quotient of c' is

  (c' y - c' x)/(y - x) = (c' y - slope c x y)/(y - x) + (slope c x y - c' x)/(y - x).

The first term is the derivative of `slope c x` at y, a function with one bounded order less. The
second is the limit of the second quotients `slope (slope c x) t y` as t → x. -/
open Set Filter Topology
namespace SparseLaw

/-- The iterated slopes of c up to order k, at distinct points of A, are bounded by C. -/
def BddSlopes (C : ℝ) : ℕ → Set ℝ → (ℝ → ℝ) → Prop
  | 0, A, c => ∀ y ∈ A, |c y| ≤ C
  | k+1, A, c => (∀ y ∈ A, |c y| ≤ C) ∧ ∀ x ∈ A, BddSlopes C k (A \ {x}) (slope c x)

namespace BddSlopes
variable {C C' : ℝ} {k : ℕ} {A : Set ℝ} {b c c' : ℝ → ℝ}

lemma bound (h : BddSlopes C k A c) : ∀ y ∈ A, |c y| ≤ C := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

lemma add (h : BddSlopes C k A b) (h' : BddSlopes C' k A c) :
    BddSlopes (C + C') k A (fun y => b y + c y) := by
  have B {b c : ℝ → ℝ} {A : Set ℝ} (h : ∀ y ∈ A, |b y| ≤ C) (h' : ∀ y ∈ A, |c y| ≤ C') :
      ∀ y ∈ A, |b y + c y| ≤ C + C' := fun y m => (abs_add_le _ _).trans (add_le_add (h y m) (h' y m))
  induction k generalizing A b c with
  | zero => exact B h h'
  | succ k ih =>
    refine ⟨B h.1 h'.1, fun x m => ?_⟩
    convert ih (h.2 x m) (h'.2 x m) using 1
    funext y; simp only [slope_def_field]; ring

lemma congr (h : BddSlopes C k A b) (e : EqOn b c A) : BddSlopes C k A c := by
  have B {b c : ℝ → ℝ} {A : Set ℝ} (h : ∀ y ∈ A, |b y| ≤ C) (e : EqOn b c A) : ∀ y ∈ A, |c y| ≤ C :=
    fun y m => e m ▸ h y m
  induction k generalizing A b c with
  | zero => exact B h e
  | succ k ih =>
    exact ⟨B h.1 e, fun x m => ih (h.2 x m) fun y n => by
      simp only [slope_def_field, e m, e n.1]⟩

/-- A pointwise limit inherits the bounds. The functions u t need them only away from t. -/
lemma limit {F : Filter ℝ} [F.NeBot] {u : ℝ → ℝ → ℝ} (h : ∀ᶠ t in F, BddSlopes C k (A \ {t}) (u t))
    (ne : ∀ y ∈ A, ∀ᶠ t in F, y ≠ t) (lim : ∀ y ∈ A, Tendsto (fun t => u t y) F (𝓝 (c y))) :
    BddSlopes C k A c := by
  have B {k} {A : Set ℝ} {u : ℝ → ℝ → ℝ} {c : ℝ → ℝ} (h : ∀ᶠ t in F, BddSlopes C k (A \ {t}) (u t))
      (ne : ∀ y ∈ A, ∀ᶠ t in F, y ≠ t) (lim : ∀ y ∈ A, Tendsto (fun t => u t y) F (𝓝 (c y))) :
      ∀ y ∈ A, |c y| ≤ C := fun y m =>
    le_of_tendsto (lim y m).abs ((h.and (ne y m)).mono fun _ g => g.1.bound y ⟨m, g.2⟩)
  induction k generalizing A u c with
  | zero => exact B h ne lim
  | succ k ih =>
    refine ⟨B h ne lim, fun x m => ih (u := fun t => slope (u t) x) ?_ (fun y n => ne y n.1)
      fun y n => ?_⟩
    · filter_upwards [h, ne x m] with t h ne
      rw [sdiff_sdiff_comm]
      exact h.2 x ⟨m, ne⟩
    · simp only [slope_def_field]
      exact ((lim y n.1).sub (lim x m)).div_const _

/-- Slopes bounded to order one make c Lipschitz. -/
lemma lipschitz (h : BddSlopes C (k+1) A c) : LipschitzOnWith C.toNNReal c A := by
  refine .of_dist_le_mul fun y m x n => ?_
  rcases eq_or_ne y x with rfl | ne
  · simp
  have e := sub_smul_slope c x y
  rw [Real.dist_eq, Real.dist_eq, ← vsub_eq_sub (c y), ← e, smul_eq_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (((h.2 x n).bound y ⟨m, ne⟩).trans (Real.le_coe_toNNReal C))
    (abs_nonneg _)

/-- The derivative is a limit of slopes, and has the same bound. -/
private lemma tendsto (h : BddSlopes C (k+1) A c) (hA : UniqueDiffOn ℝ A) {x : ℝ} (m : x ∈ A)
    (D : HasDerivWithinAt c (c' x) A x) :
    (𝓝[A \ {x}] x).NeBot ∧ Tendsto (slope c x) (𝓝[A \ {x}] x) (𝓝 (c' x)) ∧ |c' x| ≤ C := by
  have ne : (𝓝[A \ {x}] x).NeBot := accPt_principal_iff_nhdsWithin.mp (hA x m).accPt
  have lim := hasDerivWithinAt_iff_tendsto_slope.mp D
  exact ⟨ne, lim, le_of_tendsto lim.abs (eventually_mem_nhdsWithin.mono (h.2 x m).bound)⟩

/-- The derivative of a function with k + 1 bounded orders has k bounded orders. -/
theorem deriv (h : BddSlopes C (k+1) A c) (hA : UniqueDiffOn ℝ A)
    (D : ∀ x ∈ A, HasDerivWithinAt c (c' x) A x) : BddSlopes ((k+1)*C) k A c' := by
  have B {k : ℕ} {A : Set ℝ} {c c' : ℝ → ℝ} (h : BddSlopes C (k+1) A c) (hA : UniqueDiffOn ℝ A)
      (D : ∀ x ∈ A, HasDerivWithinAt c (c' x) A x) : ∀ x ∈ A, |c' x| ≤ (k+1)*C := fun x m => by
    have b := (h.tendsto hA m (D x m)).2.2
    have := mul_nonneg k.cast_nonneg ((abs_nonneg _).trans b)
    linarith
  induction k generalizing A c c' with
  | zero => exact B h hA D
  | succ k ih =>
    refine ⟨B h hA D, fun x m => ?_⟩
    obtain ⟨_, lim, -⟩ := h.tendsto hA m (D x m)
    have near : Tendsto (fun t : ℝ => t) (𝓝[A \ {x}] x) (𝓝 x) := nhdsWithin_le_nhds
    have G : BddSlopes C k (A \ {x}) (fun y => (slope c x y - c' x) / (y - x)) := by
      refine limit (u := fun t => slope (slope c x) t)
        (eventually_mem_nhdsWithin.mono (h.2 x m).2)
        (fun y n => (near.eventually_ne (Ne.symm n.2)).mono fun _ => Ne.symm) fun y n => ?_
      simp only [slope_def_field (slope c x)]
      exact (lim.const_sub _).div (near.const_sub y) (sub_ne_zero.mpr n.2)
    have E := ih (c := slope c x) (c' := fun y => (c' y - slope c x y) / (y - x)) (h.2 x m)
      (hA.inter isOpen_compl_singleton) fun y n => by
        have ne : y - x ≠ 0 := sub_ne_zero.mpr n.2
        rw [slope_fun_def_field]
        convert (((D y n.1).mono sdiff_subset).sub_const (c x)).div
          ((hasDerivWithinAt_id y _).sub_const x) ne using 1
        · rfl
        · simp only [id]; field_simp
    convert (G.add E).congr (c := slope c' x) fun y n => ?_ using 1
    · push_cast; ring
    · simp only [slope_def_field]; ring

/-- A function with k + 1 bounded orders of slopes is C^k. -/
theorem contDiffOn (h : BddSlopes C (k+1) A c) (hA : UniqueDiffOn ℝ A) : ContDiffOn ℝ k c A := by
  induction k generalizing C c with
  | zero => exact contDiffOn_zero.mpr h.lipschitz.continuousOn
  | succ k ih =>
    have ex (x) (m : x ∈ A) : ∃ y, HasDerivWithinAt c y A x := by
      obtain ⟨g, hg, e⟩ := (h.2 x m).lipschitz.extend_real
      exact ⟨g x, hasDerivWithinAt_iff_tendsto_slope.mpr (((hg.continuous.tendsto x).mono_left
        nhdsWithin_le_nhds).congr' (eventually_mem_nhdsWithin.mono fun y n => (e n).symm))⟩
    choose! c' D using ex
    push_cast
    exact (contDiffOn_succ_iff_derivWithin hA).mpr ⟨fun x m => (D x m).differentiableWithinAt,
      by simp, (ih (h.deriv hA D)).congr fun x m => (D x m).derivWithin (hA x m)⟩

end BddSlopes
end SparseLaw
