module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Tactic.Module

@[expose] public section


/-! # Mixed divided differences of Banach-valued functions

A bound on divided differences of order through k+1 implies joint C^k
regularity on the rectangle. All nodes are taken inside, so the same
criterion works up to the boundary. We permit holes in either interval
during the induction since taking a quotient removes its anchor.
-/
open Set Filter Topology
noncomputable section
namespace SparseLaw
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def RectSlopes (C : ℝ) : ℕ → Set ℝ → Set ℝ → (ℝ → ℝ → E) → Prop
  | 0, A, B, f => ∀ x ∈ A, ∀ y ∈ B, ‖f x y‖ ≤ C
  | k+1, A, B, f => (∀ x ∈ A, ∀ y ∈ B, ‖f x y‖ ≤ C) ∧
      (∀ a ∈ A, RectSlopes C k (A \ {a}) B (fun x y => slope (fun t => f t y) a x)) ∧
      (∀ b ∈ B, RectSlopes C k A (B \ {b}) (fun x y => slope (f x) b y))

namespace RectSlopes
variable {A B : Set ℝ} {f g : ℝ → ℝ → E} {C D : ℝ} {k : ℕ}
lemma bound (h : RectSlopes C k A B f) : ∀ x ∈ A, ∀ y ∈ B, ‖f x y‖ ≤ C := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

lemma swap (h : RectSlopes C k A B f) : RectSlopes C k B A (fun y x => f x y) := by
  induction k generalizing A B f with
  | zero => exact fun y hy x hx => h x hx y hy
  | succ k ih => exact ⟨fun y hy x hx => h.1 x hx y hy,
      fun y hy => ih (h.2.2 y hy), fun x hx => ih (h.2.1 x hx)⟩

lemma add (h : RectSlopes C k A B f) (h' : RectSlopes D k A B g) :
    RectSlopes (C+D) k A B (fun x y => f x y + g x y) := by
  have H {k : ℕ} {A B : Set ℝ} {f g : ℝ → ℝ → E}
      (h : RectSlopes C k A B f) (h' : RectSlopes D k A B g) :=
    fun x hx y hy => (norm_add_le _ _).trans (add_le_add (h.bound x hx y hy) (h'.bound x hx y hy))
  induction k generalizing A B f g with
  | zero => exact H h h'
  | succ k ih =>
    refine ⟨H h h',fun x hx => ?_,fun y hy => ?_⟩
    · convert ih (h.2.1 x hx) (h'.2.1 x hx) using 3
      simp only [slope_def_module]; module
    · convert ih (h.2.2 y hy) (h'.2.2 y hy) using 3
      simp only [slope_def_module]; module

lemma mono (h : RectSlopes C k A B f) (e : C ≤ D) : RectSlopes D k A B f := by
  induction k generalizing A B f with
  | zero => exact fun _ x _ y => (h _ x _ y).trans e
  | succ k ih => exact ⟨fun _ x _ y => (h.1 _ x _ y).trans e,
      fun _ x => ih (h.2.1 _ x),fun _ y => ih (h.2.2 _ y)⟩

lemma pred (h : RectSlopes C (k+1) A B f) : RectSlopes C k A B f := by
  induction k generalizing A B f with
  | zero => exact h.1
  | succ k ih => exact ⟨h.1,fun _ x => ih (h.2.1 _ x),fun _ y => ih (h.2.2 _ y)⟩

lemma cong (h : RectSlopes C k A B f) (e : ∀ x ∈ A, ∀ y ∈ B, g x y = f x y) :
    RectSlopes C k A B g := by
  induction k generalizing A B f g with
  | zero => exact fun x hx y hy => by rw [e x hx y hy]; exact h x hx y hy
  | succ k ih =>
    refine ⟨fun x hx y hy => by rw [e x hx y hy]; exact h.1 x hx y hy,
      fun a ha => ih (h.2.1 a ha) ?_,fun b hb => ih (h.2.2 b hb) ?_⟩
    · intro x hx y hy
      simp only [slope_def_module,e x hx.1 y hy,e a ha y hy]
    · intro x hx y hy
      simp only [slope_def_module,e x hx y hy.1,e x hx b hb]

lemma limit {F : Filter ℝ} [F.NeBot] {u : ℝ → ℝ → ℝ → E}
    (H : ∀ᶠ t in F, RectSlopes C k (A \ {t}) B (u t))
    (ne : ∀ x ∈ A, ∀ᶠ t in F, x ≠ t)
    (L : ∀ x ∈ A, ∀ y ∈ B, Tendsto (fun t => u t x y) F (𝓝 (f x y))) :
    RectSlopes C k A B f := by
  have b {k : ℕ} {u : ℝ → ℝ → ℝ → E} {A B : Set ℝ} {f : ℝ → ℝ → E}
      (H : ∀ᶠ t in F, RectSlopes C k (A \ {t}) B (u t))
      (ne : ∀ x ∈ A, ∀ᶠ t in F, x ≠ t)
      (L : ∀ x ∈ A, ∀ y ∈ B, Tendsto (fun t => u t x y) F (𝓝 (f x y))) :=
    fun x hx y hy => le_of_tendsto (L x hx y hy).norm
      ((H.and (ne x hx)).mono fun _ h => h.1.bound x ⟨hx,h.2⟩ y hy)
  induction k generalizing A B f u with
  | zero => exact b H ne L
  | succ k ih =>
    refine ⟨b H ne L, fun a ha => ih (u := fun t x y => slope (fun z => u t z y) a x)
      ?_ (fun x h => ne x h.1) ?_,fun a ha => ih (u := fun t x y => slope (u t x) a y)
      (H.mono fun _ h => h.2.2 a ha) ne ?_⟩
    · filter_upwards [H,ne a ha] with t ht ht'
      rw [sdiff_sdiff_comm]
      exact ht.2.1 a ⟨ha,ht'⟩
    · intro x hx y hy
      simp only [slope_def_module]
      exact ((L x hx.1 y hy).sub (L a ha y hy)).const_smul _
    · intro x hx y hy
      simp only [slope_def_module]
      exact ((L x hx y hy.1).sub (L x hx a ha)).const_smul _

lemma lip (h : RectSlopes C (k+1) A B f) {y : ℝ} (hy : y ∈ B) :
    LipschitzOnWith C.toNNReal (fun x => f x y) A := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx a ha => ?_
  rcases eq_or_ne x a with rfl|ne
  · simp
  have e := sub_smul_slope (fun t => f t y) a x
  rw [dist_eq_norm,Real.dist_eq,← vsub_eq_sub (f x y),← e,norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (((h.2.1 a ha).bound x ⟨hx,ne⟩ y hy).trans
    (Real.le_coe_toNNReal C)) (abs_nonneg _)

variable [CompleteSpace E]

lemma partial_x (h : RectSlopes C (k+2) A B f) (ha : UniqueDiffOn ℝ A)
    {x y : ℝ} (hx : x ∈ A) (hy : y ∈ B) :
    HasDerivWithinAt (fun t => f t y) (derivWithin (fun t => f t y) A x) A x := by
  have := accPt_principal_iff_nhdsWithin.mp (ha x hx).accPt
  have a : Cauchy (𝓝[A \ {x}] x) := cauchy_nhds.mono nhdsWithin_le_nhds
  obtain ⟨v,hv⟩ := CompleteSpace.complete
    (a.map_of_le ((h.2.1 x hx).lip hy).uniformContinuousOn (le_principal_iff.mpr self_mem_nhdsWithin))
  have H : HasDerivWithinAt (fun t => f t y) v A x := hasDerivWithinAt_iff_tendsto_slope.mpr hv
  exact H.differentiableWithinAt.hasDerivWithinAt


omit [CompleteSpace E] in
private lemma deriv_bound (h : RectSlopes C (k+1) A B f) (ha : UniqueDiffOn ℝ A)
    {x y : ℝ} (hx : x ∈ A) (hy : y ∈ B) {v : E}
    (D : HasDerivWithinAt (fun t => f t y) v A x) : ‖v‖ ≤ C := by
  have := accPt_principal_iff_nhdsWithin.mp (ha x hx).accPt
  exact le_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.mp D).norm
    (eventually_mem_nhdsWithin.mono fun _ ht => (h.2.1 x hx).bound _ ht _ hy)

omit [CompleteSpace E] in
/-- A partial derivative costs one order. For the same coordinate, split
the new quotient at the secant. For the other coordinate, commute the
quotient with the derivative. -/
lemma deriv (h : RectSlopes C (k+1) A B f) (hc : 0 ≤ C) (ha : UniqueDiffOn ℝ A)
    (D : ∀ x ∈ A, ∀ y ∈ B, HasDerivWithinAt (fun z => f z y) (g x y) A x) :
    RectSlopes ((k+1)*C) k A B g := by
  induction k generalizing A B f g with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul]
    exact fun x hx y hy => h.deriv_bound ha hx hy (D x hx y hy)
  | succ k ih =>
    refine ⟨fun x hx y hy => (h.deriv_bound ha hx hy (D x hx y hy)).trans
      (le_mul_of_one_le_left hc (by simp; positivity)), fun a ha' => ?_, fun b hb => ?_⟩
    · let q := fun x y => slope (fun z => f z y) a x
      have H := h.2.1 a ha'
      have first : RectSlopes ((k+1)*C) k (A \ {a}) B
          (fun x y => (x-a)⁻¹ • (g x y - q x y)) := by
        refine ih H (ha.inter isOpen_compl_singleton) ?_
        intro x hx y hy
        have n : x-a ≠ 0 := sub_ne_zero.mpr hx.2
        have U := (((hasDerivWithinAt_id x (A \ {a})).sub_const a).inv n).smul
          (((D x hx.1 y hy).mono sdiff_subset).sub_const (f a y))
        simp only [slope_def_module,q]
        refine U.congr_deriv ?_
        simp only [id_eq,Pi.inv_apply,div_eq_mul_inv,pow_two,mul_inv]
        module
      have second : RectSlopes C k (A \ {a}) B
          (fun x y => (x-a)⁻¹ • (q x y - g a y)) := by
        have N : Tendsto id (𝓝[A \ {a}] a) (𝓝 a) := nhdsWithin_le_nhds
        have := accPt_principal_iff_nhdsWithin.mp (ha a ha').accPt
        refine limit (u := fun t x y => slope (fun r => q r y) t x)
          (eventually_mem_nhdsWithin.mono (fun _ t => H.2.1 _ t))
          (fun x hx => (N.eventually_ne (Ne.symm hx.2)).mono fun _ => Ne.symm) ?_
        intro x hx y hy
        have lim : Tendsto (fun t => q t y) (𝓝[A \ {a}] a) (𝓝 (g a y)) :=
          hasDerivWithinAt_iff_tendsto_slope.mp (D a ha' y hy)
        simp only [slope_def_module (fun r => q r y)]
        exact ((N.const_sub x).inv₀ (sub_ne_zero.mpr hx.2)).smul (lim.const_sub _)
      have e := first.add second
      rw [show ((k:ℝ)+1)*C+C = (↑(k+1:ℕ)+1:ℝ)*C by push_cast; ring] at e
      refine e.cong fun x _ y _ => ?_
      simp only [slope_def_module (fun z => g z y),← smul_add,sub_add_sub_cancel]
    · refine (ih (g := fun x y => slope (g x) b y) (h.2.2 b hb) ha ?_).mono ?_
      · intro x hx y hy
        simp only [slope_def_module]
        exact ((D x hx y hy.1).sub (D x hx b hb)).const_smul _
      · push_cast; linarith

end RectSlopes
end SparseLaw
