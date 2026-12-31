module

public import SparseLaw.Slope.PoissonSpeedWindow

@[expose] public section


/-! # Mixed partials in arbitrary orders of the marked positions and price

A direction varies one coordinate at a time. Relative estimates keep the
original positive denominator for every derivative of the numerator.
-/
open Real
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward

structure Chart (X I : Type) where
  valid : X → Prop
  move : I → X → ℝ → X
  base : ∀ i x, move i x 0 = x

namespace Chart
variable {X I : Type} (D : Chart X I)
def Partial (i : I) (f g : X → ℝ) :=
  ∀ x, D.valid x → HasDerivAt (fun t => f (D.move i x t)) (g x) 0

def Jet (w : X → ℝ) : ℕ → (X → ℝ) → Prop
  | 0, f => (∀ x, D.valid x → |f x| ≤ w x) ∧
    ∀ i x, D.valid x → ContinuousAt (fun t => f (D.move i x t)) 0
  | n+1, f => (∀ x, D.valid x → |f x| ≤ w x) ∧
    ∀ i, ∃ g, D.Partial i f g ∧ Jet w n g

abbrev Bound (n : ℕ) (M : ℝ) := D.Jet (fun _ => M) n
variable {D} {n : ℕ} {w v f g : X → ℝ} {M N : ℝ}

lemma Jet.val (h : D.Jet w n f) : ∀ x, D.valid x → |f x| ≤ w x := by
  cases n <;> rw [Jet] at h
  exact h.1
  exact h.1

lemma Jet.cont (h : D.Jet w n f) (i : I) (x : X) (p : D.valid x) :
    ContinuousAt (fun t => f (D.move i x t)) 0 := by
  cases n <;> rw [Jet] at h
  exact h.2 i x p
  obtain ⟨_,d,_⟩ := h.2 i
  exact (d x p).continuousAt

lemma Jet.lower (h : D.Jet w (n+1) f) : D.Jet w n f := by
  induction n generalizing f with
  | zero => exact ⟨h.val,h.cont⟩
  | succ n ih =>
    rw [Jet] at h ⊢
    refine ⟨h.1,fun i => ?_⟩
    obtain ⟨g,d,b⟩ := h.2 i
    exact ⟨g,d,ih b⟩

lemma Jet.mono (h : D.Jet w n f) (a : ∀ x, D.valid x → w x ≤ v x) : D.Jet v n f := by
  induction n generalizing f with
  | zero => exact ⟨fun x p => (h.val x p).trans (a x p), h.cont⟩
  | succ n ih =>
    rw [Jet] at h ⊢
    refine ⟨fun x p => (h.1 x p).trans (a x p),fun i => ?_⟩
    obtain ⟨g,d,b⟩ := h.2 i
    exact ⟨g,d,ih b⟩

lemma Jet.add (h : D.Jet w n f) (k : D.Jet v n g) :
    D.Jet (fun x => w x + v x) n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero => exact ⟨fun x p => (abs_add_le _ _).trans (add_le_add (h.val x p) (k.val x p)), fun i x p => (h.cont i x p).add (k.cont i x p)⟩
  | succ n ih =>
    rw [Jet] at h k ⊢
    refine ⟨fun x p => (abs_add_le _ _).trans (add_le_add (h.1 x p) (k.1 x p)),fun i => ?_⟩
    obtain ⟨a,d,b⟩ := h.2 i
    obtain ⟨z,u,t⟩ := k.2 i
    exact ⟨_,fun x p => (d x p).add (u x p),ih b t⟩

lemma Jet.neg (h : D.Jet w n f) : D.Jet w n (fun x => -f x) := by
  induction n generalizing f with
  | zero => exact ⟨fun x p => (abs_neg _).trans_le (h.val x p), fun i x p => (h.cont i x p).neg⟩
  | succ n ih =>
    rw [Jet] at h ⊢
    refine ⟨fun x p => (abs_neg _).trans_le (h.1 x p),fun i => ?_⟩
    obtain ⟨a,d,b⟩ := h.2 i
    exact ⟨_,fun x p => (d x p).neg,ih b⟩

lemma Jet.mul (h : D.Jet w n f) (k : D.Jet v n g) :
    D.Jet (fun x => 2^n*(w x*v x)) n (fun x => f x*g x) := by
  induction n generalizing f g with
  | zero =>
    refine ⟨?_,fun i x p => (h.cont i x p).mul (k.cont i x p)⟩
    intro x p
    simp only [pow_zero,one_mul,abs_mul]
    exact mul_le_mul (h.val x p) (k.val x p) (abs_nonneg _) ((abs_nonneg _).trans (h.val x p))
  | succ n ih =>
    have a := h.lower
    have b := k.lower
    rw [Jet] at h k ⊢
    refine ⟨fun x p => ?_,fun i => ?_⟩
    · exact ((ih a b).val x p).trans (by rw [pow_succ]; linarith [(ih a b).val x p,abs_nonneg (f x*g x)])
    obtain ⟨u,d,l⟩ := h.2 i
    obtain ⟨z,e,t⟩ := k.2 i
    refine ⟨fun x => u x*g x+f x*z x,fun x p => ?_,
      ((ih l b).add (ih a t)).mono (fun x _ => by apply le_of_eq; rw [pow_succ]; ring)⟩
    simpa only [D.base] using! (d x p).mul (e x p)

lemma Jet.scale (h : D.Jet w n f) (c : ℝ) :
    D.Jet (fun x => |c| *w x) n (fun x => c*f x) := by
  induction n generalizing f with
  | zero =>
    refine ⟨?_,fun i x p => (h.cont i x p).const_mul c⟩
    intro x p
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.val x p) (abs_nonneg _)
  | succ n ih =>
    rw [Jet] at h ⊢
    refine ⟨fun x p => ?_,fun i => ?_⟩
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h.1 x p) (abs_nonneg _)
    obtain ⟨g,d,b⟩ := h.2 i
    exact ⟨_,fun x p => (d x p).const_mul c,ih b⟩

def First (n : ℕ) (M : ℝ) (f : X → ℝ) (D : Chart X I) :=
  ∀ i, ∃ g, D.Partial i f g ∧ D.Bound n M g

def chainCost (M : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => max 1 (2^n*(chainCost M n*M))

lemma compose {F : ℝ → ℝ} (k : SmoothBound n F 1) (a : D.First n M f) :
    D.Bound n (chainCost M n) (fun x => F (f x)) := by
  induction n generalizing F with
  | zero =>
    refine ⟨fun x _ => k.val _,fun i x p => ?_⟩
    obtain ⟨g,d,_⟩ := a i
    exact k.smooth.continuous.continuousAt.comp (d x p).continuousAt
  | succ n ih =>
    unfold Bound
    rw [Jet]
    refine ⟨fun x _ => (k.val _).trans (le_max_left _ _),fun i => ?_⟩
    have b : D.First n M f := by
      intro j
      obtain ⟨u,d,h⟩ := a j
      exact ⟨_,d,h.lower⟩
    obtain ⟨u,d,h⟩ := b i
    refine ⟨_,fun x p => ?_,((ih k.prime b).mul h).mono (fun _ _ => le_max_right _ _)⟩
    have v := d x p
    have t := (k.diff (f (D.move i x 0))).comp 0 v
    rw [D.base] at t
    exact t

theorem primitive {F G : ℝ → ℝ} (k : SmoothBound n G 1) (a : D.First n M f)
    (d : ∀ x, HasDerivAt F (G x) x) :
    D.First n (2^n*(chainCost M n*M)) (fun x => F (f x)) := by
  intro i
  obtain ⟨u,t,h⟩ := a i
  refine ⟨_,fun x p => ?_,(compose k a).mul h⟩
  have j := (d (f (D.move i x 0))).comp 0 (t x p)
  rw [D.base] at j
  exact j

end Chart
end SparseLaw.Slope.LogInsert.Inward
