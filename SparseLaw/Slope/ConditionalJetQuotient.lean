module

public import SparseLaw.Slope.ConditionalJetSolve
public import SparseLaw.Slope.ConditionalJetRegular

@[expose] public section


/-! # Dividing the cleared linear system

The first node fixes both w and t. Each further quotient takes its
top-order coefficients at the moving right node. Thus the opposite
end of the full node list always carries the scalar column.
-/
open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet
open Stationary.Tree Parameters Regular

variable {I : Type} {P : I → Parameters} {l : Filter (Node I)} {k : ℕ}
  {D : ℝ≥0} {w t : I → ℝ} {ρ : Node I → ℝ} {a b c G f Z : Node I → Ω → ℝ}

lemma Tame.of_small {J : Type} {Q : J → Parameters} {m : Filter J} {s : J → ℝ}
    (h : Tendsto s m (𝓝 0)) : Tame Q m (fun i _ => s i) := by
  apply Tame.of_bound zero_le_one (fun _ => measurable_const)
  filter_upwards [h.eventually (Metric.ball_mem_nhds (0:ℝ) one_pos)] with i hi _
  simpa [Real.dist_eq] using hi.le

def quot (ρ : Node I → ℝ) (i : Node (Node I)) :=
  (i.2-i.1.2)⁻¹ * (ρ (active i)-ρ (anchor i))

lemma solves_quotient {u v : Node (Node I) → ℝ} {m : ℝ} (U : Tame (base P) l Z)
    (z : ∀ᶠ i in l, (∫ y, Z i y ∂(base P i).env) = m)
    {A B C H F : Node (Node I) → Ω → ℝ} {s : Node (Node I) → ℝ}
    (e : ∀ᶠ i in pairs l, Equation (base (base P) i) (u i) (v i)
      (A i) (B i) (C i) (H i) (F i) (diff Z i) (s i)) :
    Solves (base (base P)) (pairs l) u v A B C H F (diff Z) s := by
  refine ⟨fun i => ((U.meas _).sub (U.meas _)).const_mul _,fun j hj => ?_,?_,e⟩
  · filter_upwards [left.eventually (U.mem j hj),right.eventually (U.mem j hj)] with i x y
    exact (y.sub x).const_mul _
  filter_upwards [left.eventually z,right.eventually z,left.eventually U.integrable,
    right.eventually U.integrable] with i x y g h
  unfold diff
  change (∫ a, _ ∂(base P (active i)).env) = 0
  rw [integral_const_mul,integral_sub h g,y,show (∫ a, Z (anchor i) a ∂(base P (active i)).env) = m
    from x,sub_self,mul_zero]

theorem linear_regular (cap : 1 < (D:ℝ))
    (L : Linear D (base P) l (w ∘ Prod.fst) (t ∘ Prod.fst) a b c G)
    (A : Regular k P l a) (B : Regular k P l b) (C : Regular k P l c)
    (H : Regular k P l G) (F : Regular k P l f)
    (S : Solves (base P) l (w ∘ Prod.fst) (t ∘ Prod.fst) a b c G f Z ρ) :
    Regular k P l Z ∧ Regular k P l (fun i _ => ρ i) := by
  induction k generalizing I with
  | zero => exact L.solve cap S A B C H F
  | succ k ih =>
    obtain ⟨U,V⟩ := L.solve cap S A.tame B.tame C.tame H.tame F.tame
    obtain ⟨X,R⟩ := ih (P := base P) (w := w ∘ Prod.fst) (t := t ∘ Prod.fst)
      (L.comp left) A.2.1 B.2.1 C.2.1 H.2.1 F.2.1 (S.comp left)
    obtain ⟨Y,T⟩ := ih (P := base P) (w := w ∘ Prod.fst) (t := t ∘ Prod.fst)
      (L.comp (φ := active) right) A.2.2.1 B.2.2.1 C.2.2.1 H.2.2.1 F.2.2.1 (S.comp (φ := active) right)
    have v : Regular k (base P) (pairs l) (fun i _ => t i.1.1) := by
      exact fixed (a := fun (i : Node I) _ => t i.1) (Tame.of_small (L.small.comp left))
    have q := (L.comp left).cap
    have force := (F.2.2.2.sub (R.mul H.2.2.2)).sub (v.mul
      (((A.2.2.2.mul X).add (B.2.2.2.mul (X.side q false))).add
        (C.2.2.2.mul (X.side q true))))
    obtain ⟨E,K⟩ := ih (P := base P) (w := w ∘ Prod.fst) (t := t ∘ Prod.fst)
      (ρ := quot ρ) (Z := diff Z) (L.comp (φ := active) right) A.2.2.1 B.2.2.1 C.2.2.1 H.2.2.1 force
      (solves_quotient (u := (w ∘ Prod.fst) ∘ active) (v := (t ∘ Prod.fst) ∘ active) U S.zero (by
        filter_upwards [left.eventually S.eq,right.eventually S.eq] with i s₁ s₂
        filter_upwards [s₁,s₂] with y e₁ e₂
        have eq := congrArg (fun r : ℝ => (i.2-i.1.2)⁻¹*r) (congrArg₂ (· - ·) e₂ e₁)
        simp only [perturb,forceAt,update,Function.comp_apply] at eq ⊢
        have H (W : Ω → ℝ) :
            childSum W true (split y).1.1 (split y).2 = sumAt true W y := rfl
        simp only [H,side_diff,diff,quot,active,anchor,base] at eq ⊢
        linarith only [eq]))
    exact ⟨⟨U,X,Y,E⟩,V,R,T,K⟩

end SparseLaw.Slightly.ConditionalJet
