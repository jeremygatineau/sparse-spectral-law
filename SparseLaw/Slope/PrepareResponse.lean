module

public import SparseLaw.Slope.Box

@[expose] public section


/-! # Cancellation of the two linear pins for a scalar test -/

noncomputable section
namespace SparseLaw.Slope
open MessageLaw

private lemma unpin {x a b ρ : ℝ} (hp : 0 < ρ)
    (h : |x - a| ≤ ρ*b) (k : |x + a| ≤ ρ*b) : |ρ⁻¹*x| ≤ b := by
  rw [abs_mul, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp]
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  obtain ⟨k₁,k₂⟩ := abs_le.mp k
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma unpin_jet (K : Jet) (u w : ℝ → ℝ) (ρ a : ℝ) (hp : 0 < ρ)
    (h : (K.sub (Jet.plain.scale a)).Controls (fun x => ρ*u x) (fun x => ρ*w x))
    (k : (K.sub (Jet.plain.scale (-a))).Controls (fun x => ρ*u x) (fun x => ρ*w x)) :
    (K.scale ρ⁻¹).Controls u w := by
  intro x hx
  specialize h x hx
  specialize k x hx
  simp only [Jet.sub, Jet.scale, Jet.plain, mul_one, mul_zero, sub_zero, sub_neg_eq_add] at h k
  refine ⟨unpin hp h.1 k.1, ?_⟩
  change |ρ⁻¹ * K.curv x| ≤ _
  rw [abs_mul, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp]
  exact h.2

lemma scalar_response {D : Bounds} {T m q d : ℝ} (A : Control D T m)
    {P S U : FiniteLaw} (row : D.Row q P S U)
    (sub : Subinvariant D.d q A.ε P S U) (ls : Large T m S) (lu : Large T m U)
    (hd : 0 < d) (hq : 0 < q) (he : d = D.d)
    (J : Jet) (hj : J.Controls (A.u P) (A.w P)) :
    ((H d q hd hq S U J).scale A.ρ⁻¹).Controls (A.u P) (A.w P) := by
  subst d
  have neg : (J.scale (-1)).Controls (A.u P) (A.w P) := by
    intro x hx
    simpa [Jet.scale] using hj x hx
  have pins := A.response row sub ls lu J (J.scale (-1))
  refine unpin_jet _ _ _ _ (A.η * J.slope 0) A.ρpos (pins true hj neg) ?_
  rw [← mul_neg, ← neg_one_mul (J.slope 0)]
  exact pins false hj neg

end SparseLaw.Slope
