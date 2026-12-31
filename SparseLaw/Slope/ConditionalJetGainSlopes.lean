module

public import SparseLaw.Slope.ConditionalJetPrice

@[expose] public section


/-! # Passing the uniform length estimate to every parameter filter -/
open Set Filter Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet
open Stationary.Tree Parameters

lemma trim {C : ℝ} {s t : Set ℝ} {f : ℝ → ℝ} {k n : ℕ}
    (h : BddSlopes C n s f) (u : t ⊆ s) (v : k ≤ n) : BddSlopes C k t f := by
  induction k generalizing n t s f with
  | zero => exact fun x hx => h.bound x (u hx)
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      exact ⟨fun x hx => h.bound x (u hx),fun x hx => ih (h.2 x (u hx))
        (sdiff_subset_sdiff u (Subset.refl _)) (by omega)⟩

lemma from_scalar {I : Type} {P : I → Parameters} {l : Filter (Node I)}
    {k : ℕ} {f : Node I → Ω → ℝ} {C : ℝ} (p : 0 ≤ C)
    (m : ∀ i, Measurable (f i)) (s : I → Set ℝ) (h : ∀ᶠ i in l, i.2 ∈ s i.1)
    (u : ∀ i w, BddSlopes C k (s i) (fun x => f (i,x) w)) : Regular k P l f := by
  classical
  have T : Tame (base P) l f :=
    Tame.of_bound p m (h.mono fun i hi w => (u i.1 w).bound i.2 hi)
  induction k generalizing I with
  | zero => exact T
  | succ k ih =>
    refine ⟨T,Regular.fixed (a := f) (T.comp left),?_,?_⟩
    · exact ih (fun i => m (active i)) (fun i : Node I => s i.1)
        (right.eventually h) (fun i w => trim (u i.1 w) (Subset.refl _) (Nat.le_succ k))
        (T.comp (φ := active) right)
    let t := fun i : Node I => if i.2 ∈ s i.1 then s i.1 \ {i.2} else ∅
    have a : ∀ᶠ i in pairs l, i.2 ∈ t i.1 := by
      filter_upwards [left.eventually h,right.eventually h,distinct] with i x y z
      rw [show t i.1 = s i.1.1 \ {i.1.2} from ite_eq_left x]
      exact ⟨y,z⟩
    have b (i : Node I) (w) : BddSlopes C k (t i) (fun x => diff f (i,x) w) := by
      by_cases e : i.2 ∈ s i.1
      · rw [show t i = _ from ite_eq_left e]
        apply ((u i.1 w).2 i.2 e).congr
        intro x _
        simp [diff,active,anchor,slope_def_field,div_eq_inv_mul]
      rw [show t i = ∅ from ite_eq_right e]
      cases k <;> simp [BddSlopes]
    have r (i) : Measurable (diff f i) := ((m _).sub (m _)).const_mul _
    exact ih r t a b (Tame.of_bound p r (a.mono fun i hi w => (b i.1 w).bound _ hi))

lemma gain_regular {I : Type} {P : I → Parameters} {l : Filter (Node I)}
    {D : ℝ≥0} (cap : ∀ᶠ i in l, (base P i).d ≤ D)
    (v : ∀ᶠ i in l, i.2 ∈ widths D) (k : ℕ) :
    Regular k P l (factor (base P) Prod.snd) := by
  classical
  let s := fun i => if (P i).d ≤ D then widths D else ∅
  apply from_scalar (C := (8*(D:ℝ)/3)^k) (by positivity)
    (fun i => (measurable_of_countable ((base P i).gain i.2)).comp (measurable_pi_apply 0)) s
  · filter_upwards [cap,v] with i a b
    exact (show s i.1 = widths D from ite_eq_left a).symm ▸ b
  intro i w
  by_cases e : (P i).d ≤ D
  · rw [show s i = widths D from ite_eq_left e]
    exact power_slopes e k ((w 0).2.2+1) (Subset.refl _)
  rw [show s i = ∅ from ite_eq_right e]
  cases k <;> simp [BddSlopes]

end SparseLaw.Slightly.ConditionalJet
