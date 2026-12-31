module

public import SparseLaw.Slope.ConditionalJetEstimate
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! # Uniform inverse estimate for the top divided difference -/
open MeasureTheory Filter Set Finset Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet
open Stationary.Tree Parameters AmplitudeEdge

variable {I : Type} {P : I → Parameters} {l : Filter I}
  {D : ℝ≥0} {w t ρ : I → ℝ} {a b c G f Z : I → Ω → ℝ}

theorem Linear.solve (cap : 1 < (D:ℝ)) (L : Linear D P l w t a b c G)
    (S : Solves P l w t a b c G f Z ρ) (A : Tame P l a) (B : Tame P l b)
    (C : Tame P l c) (H : Tame P l G) (F : Tame P l f) :
    Tame P l Z ∧ Tame P l (fun i _ => ρ i) := by
  have V : Tame P l Z := by
    refine ⟨S.meas,fun n hn => ?_⟩
    obtain ⟨θ,τ,p,t',_,d⟩ := ConditionalJet.direct D cap n
    choose K k h using L.estimate S A B C H F t'
    let J := ∑ j ∈ range (n+1), θ^j*K j
    have jp : 0 ≤ J := sum_nonneg fun _ _ => mul_nonneg (by positivity) (k _)
    refine ⟨J/(τ*θ^n),by positivity,?_⟩
    filter_upwards [S.mem (2*n+2) (by omega),L.cap,L.width,S.zero,
      (eventually_all_finset (range (n+1))).mpr fun i _ => h i] with i m u v z e
    let x := fun j : ℕ => lpNorm (Z i) j (P i).env
    let y := fun j : ℕ => lpNorm ((P i).forceAt (w i) (Z i)) j (P i).env
    have r : weighted θ n y ≤ (1-2*τ)*weighted θ n x := d _ u _ v _ (S.meas i) z m
    have a' : weighted θ n x ≤ ∑ j ∈ range (n+1),
        (θ^j*y (2*j+2) + τ*(θ^j*x (2*j+2)) + θ^j*K j) := by
      apply sum_le_sum
      intro j hj
      exact (mul_le_mul_of_nonneg_left (e j hj) (pow_pos p j).le).trans_eq (by unfold x y; ring)
    have lower : θ^n*x (2*n+2) ≤ weighted θ n x :=
      single_le_sum (f := fun j => θ^j*x (2*j+2)) (fun _ _ => mul_nonneg (by positivity)
        lpNorm_nonneg) (mem_range.mpr (Nat.lt_succ_self _))
    refine ⟨m.mono_exponent (by exact_mod_cast (by omega : n ≤ 2*n+2)),
      (lpNorm_mono_nat (by omega : n ≤ 2*n+2) m).trans ?_⟩
    change x (2*n+2) ≤ _
    rw [le_div_iff₀ (by positivity)]
    rw [sum_add_distrib,sum_add_distrib,← mul_sum] at a'
    unfold weighted at r lower a'
    unfold J
    linarith only [a',r,mul_le_mul_of_nonneg_left lower t'.le]
  obtain ⟨K,k,q⟩ := L.scalar_small S A B C H F one_pos
  obtain ⟨M,m,h⟩ := V.control 2 (by norm_num)
  refine ⟨V,Tame.of_bound (add_nonneg k m) (fun _ => measurable_const) ?_⟩
  filter_upwards [q,h] with i u v _
  rw [one_mul] at u
  exact u.trans (add_le_add le_rfl v.2)

end SparseLaw.Slightly.ConditionalJet
