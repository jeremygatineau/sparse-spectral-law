module

public import SparseLaw.Slope.ConditionalJetScalar
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! # Coercive estimates with arbitrary forcing at varying degrees -/
open MeasureTheory Filter Set Finset Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet
open Stationary.Tree Parameters AmplitudeEdge

structure Linear {I : Type} (D : ℝ≥0) (P : I → Parameters) (l : Filter I)
    (w t : I → ℝ) (a b c G : I → Ω → ℝ) : Prop where
  cap : ∀ᶠ i in l, (P i).d ≤ D
  width : ∀ᶠ i in l, w i ∈ widths D
  small : Tendsto t l (𝓝 0)
  nn : ∀ᶠ i in l, 0 ≤ t i
  lower : ∀ᶠ i in l, (1:ℝ)/4 ≤ ∫ y, G i y ∂(P i).env
  off : ∃ X Y, Tame P l X ∧ Tame P l Y ∧ ∀ᶠ i in l, ∀ᵐ y ∂(P i).env,
    |b i y| ≤ sumAt true (X i) y ^ 2 + sumAt true (Y i) y ^ 2
  direct : ∀ᶠ i in l, ∀ᵐ y ∂(P i).env, 0 ≤ a i y ∧ 0 ≤ c i y ∧
    0 ≤ (P i).gain (w i) (y 0) - t i * c i y

structure Solves {I : Type} (P : I → Parameters) (l : Filter I) (w t : I → ℝ)
    (a b c G f Z : I → Ω → ℝ) (ρ : I → ℝ) : Prop where
  meas : ∀ i, Measurable (Z i)
  mem : ∀ p : ℕ, 1 ≤ p → ∀ᶠ i in l, MemLp (Z i) p (P i).env
  zero : ∀ᶠ i in l, (∫ y, Z i y ∂(P i).env) = 0
  eq : ∀ᶠ i in l, Equation (P i) (w i) (t i) (a i) (b i) (c i) (G i) (f i) (Z i) (ρ i)

variable {I J : Type} {P : I → Parameters} {l : Filter I} {m : Filter J} {φ : J → I}
  {D : ℝ≥0} {w t ρ : I → ℝ} {a b c G f Z : I → Ω → ℝ}

lemma Linear.comp (L : Linear D P l w t a b c G) (k : Tendsto φ m l) :
    Linear D (P ∘ φ) m (w ∘ φ) (t ∘ φ) (a ∘ φ) (b ∘ φ) (c ∘ φ) (G ∘ φ) := by
  obtain ⟨X,Y,i,j,s⟩ := L.off
  exact ⟨k.eventually L.cap,k.eventually L.width,L.small.comp k,k.eventually L.nn,
    k.eventually L.lower,⟨_,_,i.comp k,j.comp k,k.eventually s⟩,k.eventually L.direct⟩

lemma Solves.comp (S : Solves P l w t a b c G f Z ρ) (k : Tendsto φ m l) :
    Solves (P ∘ φ) m (w ∘ φ) (t ∘ φ) (a ∘ φ) (b ∘ φ) (c ∘ φ) (G ∘ φ)
      (f ∘ φ) (Z ∘ φ) (ρ ∘ φ) :=
  ⟨fun _ => S.meas _,fun _ h => k.eventually (S.mem _ h),k.eventually S.zero,k.eventually S.eq⟩

lemma Linear.scalar_small (L : Linear D P l w t a b c G) (S : Solves P l w t a b c G f Z ρ)
    (A : Tame P l a) (B : Tame P l b) (C : Tame P l c) (H : Tame P l G) (F : Tame P l f)
    {ε : ℝ} (p : 0 < ε) : ∃ K ≥ (0:ℝ), ∀ᶠ i in l,
      |ρ i| ≤ K + ε * lpNorm (Z i) (2:ℕ) (P i).env := by
  obtain ⟨u,_,h⟩ := A.control 2 (by norm_num)
  obtain ⟨v,_,j⟩ := B.control 2 (by norm_num)
  obtain ⟨r,_,s⟩ := C.control 2 (by norm_num)
  obtain ⟨M,m,o⟩ := F.control 2 (by norm_num)
  let J := u + v*(sideCost D false 2+1) + r*(sideCost D true 2+1)
  have q := (L.small.const_mul 4).mul_const J
  rw [mul_zero,zero_mul] at q
  refine ⟨4*M,by positivity,?_⟩
  filter_upwards [L.cap,L.nn,L.lower,H.integrable,S.zero,S.eq,S.mem 2 (by norm_num),
    h,j,s,o,q.eventually (gt_mem_nhds p)] with i d x y z g e u' a' b' c' m' l'
  have r₁ := scalar d x (S.meas i) u' g a'.1 b'.1 c'.1 z y m'.1 e
  have w := side_nn D true 2
  have w' := side_nn D false 2
  have k := add_le_add (add_le_add a'.2
    (mul_le_mul_of_nonneg_right b'.2 (by positivity : 0 ≤ sideCost D false 2+1)))
    (mul_le_mul_of_nonneg_right c'.2 (by positivity : 0 ≤ sideCost D true 2+1))
  have v' := (mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 4*t i)).trans l'.le
  dsimp only at r₁
  linarith only [r₁,m'.2,mul_le_mul_of_nonneg_right v'
    (lpNorm_nonneg (f := Z i) (p := (2:ℕ)) (μ := (P i).env))]

lemma Linear.pointwise (L : Linear D P l w t a b c G) (S : Solves P l w t a b c G f Z ρ) :
    ∃ X Y, Tame P l X ∧ Tame P l Y ∧ ∀ᶠ i in l, ∀ᵐ y ∂(P i).env,
      |Z i y| ≤ |(P i).forceAt (w i) (Z i) y| +
        t i * (|cross (X i) (Z i) (split y)| + |cross (Y i) (Z i) (split y)|) +
          (|ρ i| * |G i y| + |f i y|) := by
  obtain ⟨X,Y,U,V,W⟩ := L.off
  refine ⟨X,Y,U,V,?_⟩
  filter_upwards [L.direct,L.nn,S.eq,W] with i h p e r
  filter_upwards [h,e,r] with y h e r
  let g := (P i).gain (w i) (y 0)
  let A := sumAt true (Z i) y
  let B := sumAt false (Z i) y
  have d : 1 ≤ 1+t i*a i y := le_add_of_nonneg_right (mul_nonneg p h.1)
  have q : g-t i*c i y ≤ g := sub_le_self _ (mul_nonneg p h.2.1)
  have j : 0 ≤ g := h.2.2.trans q
  have bnd : |(g-t i*c i y)*A| ≤ |g*A| := by
    rw [abs_mul,abs_mul,abs_of_nonneg h.2.2,abs_of_nonneg j]
    exact mul_le_mul_of_nonneg_right q (abs_nonneg _)
  have off : |t i*b i y*B| ≤ t i *
      (|cross (X i) (Z i) (split y)|+|cross (Y i) (Z i) (split y)|) := by
    change _ ≤ t i*(|sumAt true (X i) y ^ 2*B|+|sumAt true (Y i) y ^ 2*B|)
    rw [abs_mul (t i*b i y),abs_mul (t i),abs_of_nonneg p,
      abs_mul (sumAt true (X i) y ^ 2),abs_mul (sumAt true (Y i) y ^ 2),
      abs_of_nonneg (sq_nonneg (sumAt true (X i) y)),
      abs_of_nonneg (sq_nonneg (sumAt true (Y i) y)),← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r p) (abs_nonneg _)
  have eq : (1+t i*a i y)*Z i y =
      ((g-t i*c i y)*A-t i*b i y*B) + (f i y-ρ i*G i y) := by
    unfold perturb at e
    change _ = g*A + f i y at e
    dsimp [A,B] at *
    linarith only [e]
  refine (le_mul_of_one_le_left (abs_nonneg _) d).trans ?_
  rw [← abs_of_nonneg (zero_le_one.trans d),← abs_mul,eq]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add bnd off)) ?_)
  rw [add_comm,← abs_mul]
  exact abs_sub _ _

end SparseLaw.Slightly.ConditionalJet
