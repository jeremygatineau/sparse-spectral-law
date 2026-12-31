module

public import SparseLaw.Slope.PrimitiveAdjoint
public import SparseLaw.Slope.HigherInverse

@[expose] public section


/-! # A uniform inverse on completed first-moment differences

Solve the signed test equation first, apply the resulting lower
bound on the completion, then continue the adjoint in the same
damping parameter. Solutions commute with every weakening of the norm.
-/
open MeasureTheory Set Real
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Branch
open Weak
variable {Ω : Type} [MeasurableSpace Ω] {P : Branch Ω}
  {C : ℕ → ℝ} {n m : ℕ} {γ : ℝ}

namespace Acts
variable (a : P.Acts n)

def along (γ : ℝ) : Law n →L[ℝ] Law n :=
  ContinuousLinearMap.id ℝ (Law n) - γ • a.adjoint

lemma testing (f k : UnitTest n) {D : ℝ}
    (s : ∀ u, f.k.val u = D * (k.k.val u - γ*(P.operator k.k).val u)) (σ : Law n) :
    eval f σ = D * eval k (a.along γ σ) := by
  let A := ContinuousLinearMap.id ℝ (Samples n) - γ • a.raw
  let e (t : UnitTest n) : Samples n →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ t
  refine agree (e f) (D • ((e k).comp A)) ?_ σ
  intro u
  change anti f.k.val u = D * (anti k.k.val u - γ*(a.raw (sample n u)) k)
  rw [a.image,show (P.turn n u).val k = _ from P.eval_turn k u]
  unfold anti
  simp_rw [s]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (g := fun x => γ * (P.operator k.k).val x)
      (k.k.val.continuous.intervalIntegrable _ _)
      ((continuous_const.mul (P.operator k.k).val.continuous).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]

/-- One solution for every unit test bounds the adjoint from below. -/
theorem lower_of {D : ℝ} (p : 0 < D) (h : ∀ f : UnitTest n, ∃ k : C1, SmoothBound (n+1) k.val D ∧
    ∀ u, k.val u-γ*(P.operator k).val u = f.k.val u) (σ : Law n) : ‖σ‖ ≤ D * ‖a.along γ σ‖ := by
  apply norm_le (mul_nonneg p.le (norm_nonneg _))
  intro f
  obtain ⟨k,t,e⟩ := h f
  let l := scale p t
  have v : D • l.k = k := smul_inv_smul₀ p.ne' k
  have eq (u : ℝ) : f.k.val u = D*(l.k.val u - γ*(P.operator l.k).val u) := by
    rw [← e,← v,map_smul]
    change D*l.k.val u - γ*(D*(P.operator l.k).val u) = _
    ring
  rw [a.testing f l eq σ,norm_mul,Real.norm_of_nonneg p.le]
  exact mul_le_mul_of_nonneg_left (eval_norm _ _) p.le

theorem lower (p : 0 < C n) (h : P.Higher C) (g : γ ∈ Icc (0:ℝ) 1) (σ : Law n) :
    ‖σ‖ ≤ C n * ‖a.along γ σ‖ := by
  refine a.lower_of p (fun f => ?_) σ
  obtain ⟨⟨k,e,_⟩,b⟩ := h n 1 le_rfl γ g _ _ f.unit
  refine ⟨k,by simpa using b k e,fun u => ?_⟩
  have r := e u
  rwa [T_one] at r

theorem inverse (p : 0 < C n) (h : P.Higher C) (g : γ ∈ Icc (0:ℝ) 1) :
    Function.Bijective (a.along γ) ∧ ∀ σ, ‖σ‖ ≤ C n * ‖a.along γ σ‖ := by
  have onto := continuation (ContinuousLinearMap.id ℝ (Law n)) a.adjoint p
    (fun x => ⟨x,rfl⟩) (fun _ t => a.lower p h t) γ g
  refine ⟨⟨?_,?_⟩,a.lower p h g⟩
  · intro x y e
    have t := a.lower p h g (x-y)
    simpa [map_sub,e,sub_eq_zero] using t
  intro y
  obtain ⟨x,⟨e,_⟩,_⟩ := onto y
  exact ⟨x,e⟩

theorem consistent (b : P.Acts m) (r : n ≤ m) (p : 0 < C m) (h : P.Higher C)
    (g : γ ∈ Icc (0:ℝ) 1) {x y : Law n} {z : Law m}
    (s : a.along γ x = y) (t : b.along γ z = weaken r y) : weaken r x = z := by
  apply (b.inverse p h g).1.1
  rw [t,← s]
  change weaken r x - γ • b.adjoint (weaken r x) = weaken r (x - γ • a.adjoint x)
  rw [map_sub,map_smul,a.coherent b]

end Acts
end SparseLaw.Slope.LogInsert.Branch
