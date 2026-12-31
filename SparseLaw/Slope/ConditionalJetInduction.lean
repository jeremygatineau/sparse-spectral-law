module

public import SparseLaw.Slope.ConditionalJetQuotient

@[expose] public section


/-! # All divided differences of the surviving solution

Order the factors as t Y B A and c A. At the first split the unknown
increments have coefficients A'B', Y A', Y B and Y'B'A', respectively,
where primes indicate the active node. The forcing is (Δc) A'.
The linear induction keeps the first anchor and the active node in
these slots. In particular the full Δᵏc term still multiplies A'.
-/
open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet
open Stationary.Tree Parameters Regular

def factor {I : Type} (P : I → Parameters) (w : I → ℝ) (i : I) (y : Ω) :=
  (P i).gain (w i) (y 0)

structure Known {I : Type} (D : ℝ≥0) (P : I → Parameters) (l : Filter I)
    (w t : I → ℝ) (Y : I → Ω → ℝ) : Prop where
  cap : ∀ᶠ i in l, (P i).d ≤ D
  width : ∀ᶠ i in l, w i ∈ widths D
  small : Tendsto t l (𝓝 0)
  nn : ∀ᶠ i in l, 0 ≤ t i
  tame : Tame P l Y
  mean : ∀ᶠ i in l, (∫ y, Y i y ∂(P i).env) = 1
  lower : ∀ᶠ i in l, (1:ℝ)/4 ≤ ∫ y, column (Y i) y ∂(P i).env
  eq : ∀ᶠ i in l, ∀ᵐ y ∂(P i).env,
    Y i y + t i * column (Y i) y = (P i).forceAt (w i) (Y i) y ∧
    0 ≤ Y i y ∧ Y i y ≤ sumAt true (Y i) y ∧ 0 ≤ sumAt false (Y i) y ∧
    0 ≤ factor P w i y - t i * (Y i y * sumAt false (Y i) y)

variable {I J : Type} {P : I → Parameters} {l : Filter I} {m : Filter J}
  {D : ℝ≥0} {w t : I → ℝ} {Y : I → Ω → ℝ}

lemma Known.comp (H : Known D P l w t Y) {φ : J → I} (a : Tendsto φ m l) :
    Known D (P ∘ φ) m (w ∘ φ) (t ∘ φ) (Y ∘ φ) :=
  ⟨a.eventually H.cap,a.eventually H.width,H.small.comp a,a.eventually H.nn,
    H.tame.comp a,a.eventually H.mean,a.eventually H.lower,a.eventually H.eq⟩

lemma Known.linear {x s : I → ℝ} {Z : I → Ω → ℝ}
    (H : Known D P l w t Y) (K : Known D P l x s Z) :
    Linear D P l w t
      (fun i y => sumAt false (Z i) y * sumAt true (Z i) y)
      (fun i y => Y i y * sumAt true (Z i) y)
      (fun i y => Y i y * sumAt false (Y i) y)
      (fun i => column (Z i)) := by
  refine ⟨H.cap,H.width,H.small,H.nn,K.lower,⟨Y,Z,H.tame,K.tame,?_⟩,?_⟩
  · filter_upwards [H.eq,K.eq] with i a b
    filter_upwards [a,b] with y u v
    have p := u.2.1
    have q := v.2.1.trans v.2.2.1
    rw [abs_of_nonneg (mul_nonneg p q)]
    exact (mul_le_mul_of_nonneg_right u.2.2.1 q).trans
      (by nlinarith only [sq_nonneg (sumAt true (Y i) y - sumAt true (Z i) y),
        sq_nonneg (sumAt true (Y i) y),sq_nonneg (sumAt true (Z i) y)])
  filter_upwards [H.eq,K.eq] with i a b
  filter_upwards [a,b] with y u v
  exact ⟨mul_nonneg v.2.2.2.1 (v.2.1.trans v.2.2.1),
    mul_nonneg u.2.1 u.2.2.2.1,u.2.2.2.2⟩

theorem implicit_regular {w t : Node I → ℝ} {Y : Node I → Ω → ℝ} {l : Filter (Node I)}
    (cap : 1 < (D:ℝ)) (H : Known D (base P) l w t Y) (k : ℕ)
    (F : Regular k P l (factor (base P) w)) :
    Regular k P l Y ∧ Regular k P l (fun i _ => t i) := by
  induction k generalizing I with
  | zero => exact ⟨H.tame,Tame.of_small H.small⟩
  | succ k ih =>
    have L := H.comp left
    have R := H.comp right
    obtain ⟨U,V⟩ := ih (P := base P) (w := w ∘ anchor) (t := t ∘ anchor)
      (Y := Y ∘ anchor) L F.2.1
    obtain ⟨X,Z⟩ := ih (P := base P) (w := w ∘ active) (t := t ∘ active)
      (Y := Y ∘ active) R F.2.2.1
    have A := X.side R.cap true
    have B := X.side R.cap false
    have C := U.side L.cap false
    have M := L.linear (P := base (base P)) (x := w ∘ active) (s := t ∘ active) (Z := Y ∘ active) R
    have J := linear_regular (w := w) (t := t) (P := base P) (Z := diff Y)
      (ρ := quot t) cap M (B.mul A) (U.mul A) (U.mul C) ((X.mul B).mul A)
      (F.2.2.2.mul A) (solves_quotient (u := w ∘ anchor)
        (v := t ∘ anchor) H.tame H.mean (by
          filter_upwards [L.eq,R.eq] with i a b
          filter_upwards [a,b] with y u v
          have eq := congrArg (fun r : ℝ => (i.2-i.1.2)⁻¹*r) (congrArg₂ (· - ·) v.1 u.1)
          have T (W : Ω → ℝ) :
              childSum W true (y 0).1 (readAt Nat.succ y) = sumAt true W y := rfl
          simp only [perturb,column,forceAt,update,Function.comp_apply,T,side_diff,diff,quot,
            active,anchor,base,factor,split] at eq ⊢
          linarith only [eq]))
    exact ⟨⟨H.tame,U,X,J.1⟩,Tame.of_small H.small,V,Z,J.2⟩

end SparseLaw.Slightly.ConditionalJet
