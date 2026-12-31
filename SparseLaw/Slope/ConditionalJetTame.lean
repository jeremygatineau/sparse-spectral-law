module

public import SparseLaw.Slope.ConditionalJetColumn
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! # Finite moment estimates on a varying label space

The parameter set may depend on the requested moment. No bound in an
intersection of infinitely many shrinking intervals is required.
-/
open MeasureTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet
open Stationary.Tree Parameters
abbrev Ω := Forest Label

lemma product_bound {μ : Measure Ω} {f g : Ω → ℝ} {p : ℕ} (hf : MemLp f (2*p : ℕ) μ)
    (hg : MemLp g (2*p : ℕ) μ) :
    MemLp (fun w => f w*g w) p μ ∧ lpNorm (fun w => f w*g w) p μ ≤
      lpNorm f (2*p : ℕ) μ * lpNorm g (2*p : ℕ) μ := by
  have : ENNReal.HolderTriple (2*p : ℕ) (2*p : ℕ) p := ⟨by
    push_cast
    rw [ENNReal.mul_inv (by simp) (by simp),← add_mul,ENNReal.inv_two_add_inv_two,one_mul]⟩
  refine ⟨MemLp.mul hf hg,?_⟩
  have h := eLpNorm_smul_le_mul_eLpNorm (p := (2*p : ℕ)) (q := (2*p : ℕ)) (r := p)
    hf.aestronglyMeasurable hg.aestronglyMeasurable
  have k := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) h
  rwa [ENNReal.toReal_mul] at k

structure Tame {I : Type} (P : I → Parameters) (l : Filter I) (f : I → Ω → ℝ) : Prop where
  meas : ∀ i, Measurable (f i)
  control : ∀ p : ℕ, 1 ≤ p → ∃ C ≥ (0:ℝ), ∀ᶠ i in l,
    MemLp (f i) p (P i).env ∧ lpNorm (f i) p (P i).env ≤ C

variable {I J : Type} {P : I → Parameters} {l : Filter I} {f g : I → Ω → ℝ}
  {D : ℝ≥0} {m : Filter J} {φ : J → I}

namespace Tame

lemma comp (h : Tame P l f) (k : Tendsto φ m l) : Tame (P ∘ φ) m (f ∘ φ) := by
  refine ⟨fun _ => h.meas _,fun p a => ?_⟩
  obtain ⟨C,u,v⟩ := h.control p a
  exact ⟨C,u,k.eventually v⟩

lemma mem (h : Tame P l f) (p : ℕ) (a : 1 ≤ p) : ∀ᶠ i in l, MemLp (f i) p (P i).env := by
  obtain ⟨_,_,v⟩ := h.control p a
  exact v.mono fun _ h => h.1

lemma integrable (h : Tame P l f) : ∀ᶠ i in l, Integrable (f i) (P i).env :=
  (h.mem 1 le_rfl).mono fun _ h => h.integrable (by simp)

lemma of_bound {C : ℝ} (p : 0 ≤ C) (a : ∀ i, Measurable (f i))
    (e : ∀ᶠ i in l, ∀ w, |f i w| ≤ C) : Tame P l f := by
  refine ⟨a,fun j hj => ⟨C,p,?_⟩⟩
  filter_upwards [e] with i h
  have u : MemLp (f i) j (P i).env := MemLp.of_bound (a i).aestronglyMeasurable C
    (.of_forall h)
  have v : ∀ᵐ w ∂(P i).env, ‖u.toLp _ w‖ ≤ C :=
    u.coeFn_toLp.mono fun w t => by rw [t]; exact h w
  have k := Lp.norm_le_of_ae_bound p v
  rw [Lp.norm_toLp] at k
  exact ⟨u,by simpa [measureUnivNNReal] using! k⟩

lemma scalar {r : I → ℝ} (h : Tame P l (fun i _ => r i)) :
    ∃ C ≥ (0:ℝ), ∀ᶠ i in l, |r i| ≤ C := by
  obtain ⟨C,p,e⟩ := h.control 1 le_rfl
  refine ⟨C,p,?_⟩
  filter_upwards [e] with i h
  simpa [lpNorm_const,Real.norm_eq_abs] using h.2

lemma add (u : Tame P l f) (v : Tame P l g) : Tame P l (fun i w => f i w + g i w) := by
  refine ⟨fun i => (u.meas i).add (v.meas i),fun p a => ?_⟩
  obtain ⟨C,c,h⟩ := u.control p a
  obtain ⟨B,b,j⟩ := v.control p a
  refine ⟨C+B,by positivity,?_⟩
  filter_upwards [h,j] with i x y
  exact ⟨x.1.add y.1,(lpNorm_add_le x.1 (by exact_mod_cast a)).trans (add_le_add x.2 y.2)⟩

lemma mul (u : Tame P l f) (v : Tame P l g) : Tame P l (fun i w => f i w * g i w) := by
  refine ⟨fun i => (u.meas i).mul (v.meas i),fun p a => ?_⟩
  obtain ⟨C,c,h⟩ := u.control (2*p) (by omega)
  obtain ⟨B,b,j⟩ := v.control (2*p) (by omega)
  refine ⟨C*B,by positivity,?_⟩
  filter_upwards [h,j] with i x y
  have t := product_bound x.1 y.1
  exact ⟨t.1,t.2.trans (mul_le_mul x.2 y.2 lpNorm_nonneg c)⟩

lemma side (u : Tame P l f) (cap : ∀ᶠ i in l, (P i).d ≤ D) (b : Bool) :
    Tame P l (fun i => sumAt b (f i)) := by
  refine ⟨fun i => sum_meas b (u.meas i),fun p a => ?_⟩
  obtain ⟨C,c,h⟩ := u.control p a
  have z := side_nn D b p
  refine ⟨(sideCost D b p+1)*C,by positivity,?_⟩
  filter_upwards [h,cap] with i x hi
  have t := (P i).sum_norm hi a b (u.meas i) x.1
  exact ⟨t.1,t.2.trans (mul_le_mul_of_nonneg_left x.2 (by positivity))⟩

end Tame
end SparseLaw.Slightly.ConditionalJet
