module

public import SparseLaw.Slope.ConditionalJetLinear
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! # Absorb the switched term and the mean correction at each even order -/
open MeasureTheory Filter Set Finset Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet
open Stationary.Tree Parameters AmplitudeEdge

private lemma triangle {P : Parameters} {p : ℕ} (hp : 1 ≤ p)
    {U V X Y G f : Ω → ℝ} {ρ t : ℝ}
    (m : Measurable U) (v : MemLp V p P.env) (x : MemLp X p P.env)
    (y : MemLp Y p P.env) (g : MemLp G p P.env) (a : MemLp f p P.env) (s : 0 ≤ t)
    (h : ∀ᵐ z ∂P.env, |U z| ≤ |V z| + t * (|X z| + |Y z|) + (|ρ| * |G z| + |f z|)) :
    let N := fun F => lpNorm F p P.env
    N U ≤ N V + t*(N X+N Y) + (|ρ| *N G + N f) := by
  intro N
  have k : (1:ENNReal) ≤ p := by exact_mod_cast hp
  have b := (v.norm.add ((x.norm.add y.norm).const_smul t)).add
    ((g.norm.const_smul |ρ|).add a.norm)
  have l := h.mono fun z hz => hz.trans (le_abs_self _)
  refine (ENNReal.toReal_mono b.eLpNorm_ne_top
    (eLpNorm_mono_ae m.aestronglyMeasurable l)).trans ?_
  refine (lpNorm_add_le (v.norm.add ((x.norm.add y.norm).const_smul t)) k).trans
    (add_le_add ((lpNorm_add_le v.norm k).trans ?_)
      ((lpNorm_add_le (g.norm.const_smul |ρ|) k).trans ?_))
  · rw [lpNorm_norm v.aestronglyMeasurable,lpNorm_const_smul,coe_nnNorm,Real.norm_eq_abs,
      abs_of_nonneg s]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ s
    exact (lpNorm_add_le x.norm k).trans_eq (by
      rw [lpNorm_norm x.aestronglyMeasurable,lpNorm_norm y.aestronglyMeasurable])
  · rw [lpNorm_const_smul,coe_nnNorm,Real.norm_eq_abs,abs_abs,
      lpNorm_norm g.aestronglyMeasurable,lpNorm_norm a.aestronglyMeasurable]

variable {I : Type} {P : I → Parameters} {l : Filter I}
  {D : ℝ≥0} {w t ρ : I → ℝ} {a b c G f Z : I → Ω → ℝ}

lemma Linear.estimate (L : Linear D P l w t a b c G) (S : Solves P l w t a b c G f Z ρ)
    (A : Tame P l a) (B : Tame P l b) (C : Tame P l c) (H : Tame P l G) (F : Tame P l f)
    {ε : ℝ} (p : 0 < ε) (j : ℕ) :
    ∃ K ≥ (0:ℝ), ∀ᶠ i in l,
      let N := fun U => lpNorm U (2*j+2 : ℕ) (P i).env
      N (Z i) ≤ N ((P i).forceAt (w i) (Z i)) + ε*N (Z i) + K := by
  let q := 2*j+2
  have qp : 1 ≤ q := by unfold q; omega
  obtain ⟨X,Y,U,V,e⟩ := L.pointwise S
  obtain ⟨M,m,x⟩ := U.control (2*q) (by omega)
  obtain ⟨N,n,y⟩ := V.control (2*q) (by omega)
  obtain ⟨J,o,h⟩ := H.control q qp
  obtain ⟨R,r,g⟩ := F.control q qp
  let cost₁ := budget D (2*q) q + 1
  have cost₀ : 0 ≤ cost₁ := add_nonneg (budget_nn _ _ _) zero_le_one
  let cost₂ := cost₁*M^2 + cost₁*N^2
  have T := L.small.mul_const cost₂
  rw [zero_mul] at T
  let δ := (ε/2)/(J+1)
  have δp : 0 < δ := by unfold δ; positivity
  have small : δ*J ≤ ε/2 := by
    unfold δ
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨K,k,Q⟩ := L.scalar_small S A B C H F δp
  refine ⟨K*J+R,by positivity,?_⟩
  filter_upwards [L.cap,L.width,L.nn,e,x,y,h,g,Q,S.mem q qp,S.zero,
    T.eventually (gt_mem_nhds (half_pos p))] with i d v u z X' Y' G' f' r' j' b' t'
  have dq : 1 ≤ (P i).d*(1-(P i).s*w i) := by
    have k := (purePower_bound (P i).hd d (P i).hs (P i).eq v (le_refl 2)).1
    linarith only [k,(P i).hd]
  have direct := (update_mem (P i).law (S.meas i) b' (j := j) j' ((P i).gain (w i))
    ((P i).coefficient dq _).int (lower_term d dq j).1).comp_measurePreserving (root (P i).law)
  have left := (P i).cross_norm d qp (U.meas i) (S.meas i) X'.1 j'
  have right := (P i).cross_norm d qp (V.meas i) (S.meas i) Y'.1 j'
  have tr := triangle qp (S.meas i) direct left.1 right.1 G'.1 f'.1 u z
  let z₀ := lpNorm (Z i) q (P i).env
  have nz : 0 ≤ z₀ := lpNorm_nonneg
  have l₁ := left.2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lpNorm_nonneg X'.2 2) nz) cost₀)
  have l₂ := right.2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lpNorm_nonneg Y'.2 2) nz) cost₀)
  have cr := mul_le_mul_of_nonneg_left (add_le_add l₁ l₂) u
  have co := mul_le_mul_of_nonneg_right t'.le nz
  have mz := lpNorm_mono_nat (show 2 ≤ q by unfold q; omega) j'
  have sc := mul_le_mul (r'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left mz δp.le)))
    G'.2 lpNorm_nonneg (by positivity)
  have sd := mul_le_mul_of_nonneg_right small nz
  dsimp only [cost₂,cost₁,z₀] at co cr sd
  dsimp only [forceAt] at tr ⊢
  linarith only [tr,cr,co,sc,sd,f'.2]

end SparseLaw.Slightly.ConditionalJet
