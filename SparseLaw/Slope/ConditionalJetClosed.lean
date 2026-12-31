module

public import SparseLaw.Slope.ConditionalJetFamily
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! # Strong Lipschitz continuity at every finite moment through w=0 -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner.Trial
open Slightly Slightly.ConditionalJet Stationary.Tree AmplitudeEdge

theorem closed_lipschitz (D : ℝ) (cap : 1 < D) (n : ℕ) :
    ∃ η > (0:ℝ), ∃ L > (0:ℝ), ∀ {d : ℝ≥0} (hd : 1 < (d:ℝ)), (d:ℝ) ≤ D →
    ∀ x ∈ Icc 0 η, ∀ y ∈ Icc 0 η, ∀ {Y Z t r δ ε},
      Chosen hd D x Y t δ → Chosen hd D y Z r ε →
      lpNorm (Y-Z) (2*n+2 : ℕ) (parameters hd).env + |δ-ε| ≤ L*|x-y| := by
  obtain ⟨M,p,h⟩ := uniform D (2*(2*n+2))
  obtain ⟨v,a,K,k,g⟩ := Chosen.scalars D
  have dp := zero_lt_one.trans cap
  have e := Real.coe_toNNReal D dp.le
  obtain ⟨u,b,L,w,c⟩ := fixed_comparison D.toNNReal (by rwa [e]) n
    (zero_le_one.trans p) k.le
  let η := min v (min (1/(8*D)) (u/2))
  have price {x} (hx : x ∈ Icc 0 η) :
      x ≤ v ∧ x ∈ Parameters.widths D.toNNReal ∧ 2*x ≤ u := by
    obtain ⟨i,l⟩ := le_min_iff.mp hx.2
    obtain ⟨j,s⟩ := le_min_iff.mp l
    exact ⟨i,⟨hx.1,by rw [e]; exact j⟩,by linarith⟩
  refine ⟨η,by unfold η; positivity,L+K,by positivity,?_⟩
  intro d hd upper x hx y hy Y Z t r δ ε A B
  obtain ⟨a₁,a₂,a₃⟩ := price hx
  obtain ⟨b₁,b₂,_⟩ := price hy
  obtain ⟨t₀,t₁,t₂⟩ := g A B a₁ b₁
  have r₀ := (g B A b₁ a₁).1.1
  obtain ⟨f,F⟩ := A.moments upper (by omega : 0 < 2*(2*n+2)) p (fun T => (h T).2)
  obtain ⟨j,J⟩ := B.moments upper (by omega : 0 < 2*(2*n+2)) p (fun T => (h T).2)
  obtain ⟨m,l,q,z⟩ := A.data
  obtain ⟨o,s,i,e'⟩ := B.data
  have D₀ : (1:ENNReal) ≤ (2*(2*n+2) : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2*(2*n+2))
  have zero : (∫ w, (Y-Z) w ∂(parameters hd).env) = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub (f.integrable D₀) (j.integrable D₀),q,i,sub_self]
  rw [add_mul]
  exact add_le_add (c (parameters hd) (by rw [e]; exact upper) x a₂ y b₂ t
    ⟨t₀.1,t₀.2.trans a₃⟩ r r₀ t₁ Y Z m o l s zero z e' f j F J) t₂

theorem closed_family (D : ℝ) (cap : 1 < D) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ∃ η > (0:ℝ), ∃ L > (0:ℝ), ∀ {d : ℝ≥0} (hd : 1 < (d:ℝ)), (d:ℝ) ≤ D →
      ∃ (Y : ℝ → Forest Label → ℝ) (t δ : ℝ → ℝ)
        (Z : ℝ → Lp ℝ p (parameters hd).env × ℝ),
      (∀ x ∈ Icc 0 η, Chosen hd D x (Y x) (t x) (δ x) ∧
        (Z x).1 =ᵐ[(parameters hd).env] Y x ∧ (Z x).2 = δ x) ∧
      ∀ x ∈ Icc 0 η, ∀ y ∈ Icc 0 η, ‖Z x - Z y‖ ≤ L*|x-y| := by
  classical
  obtain ⟨n,b⟩ := ENNReal.exists_nat_gt hp
  have l : p ≤ ((2*n+2 : ℕ) : ENNReal) :=
    b.le.trans (by exact_mod_cast (by omega : n ≤ 2*n+2))
  obtain ⟨r,a,h⟩ := choose_family D cap
  obtain ⟨u,v,L,w,c⟩ := closed_lipschitz D cap n
  obtain ⟨M,j,g⟩ := uniform D (2*n+2)
  refine ⟨min r u,lt_min a v,L,w,?_⟩
  intro d hd upper
  obtain ⟨Y,t,δ,A⟩ := h hd upper
  let S := Icc 0 (min r u)
  have q (x) (hx : x ∈ S) := A x ⟨hx.1,hx.2.trans (min_le_left _ _)⟩
  have f (x) (hx : x ∈ S) := ((q x hx).moments upper
    (by omega : 0 < 2*n+2) j (fun T => (g T).2)).1
  let V (x) : Lp ℝ p (parameters hd).env :=
    if hx : x ∈ S then ((f x hx).mono_exponent l).toLp _ else 0
  have e (x) (hx : x ∈ S) : V x =ᵐ[(parameters hd).env] Y x := by
    unfold V
    rw [dite_eq_left hx]
    exact MemLp.coeFn_toLp _
  refine ⟨Y,t,δ,fun x => (V x,δ x),fun x hx => ⟨q x hx,e x hx,rfl⟩,?_⟩
  intro x hx y hy
  have H := c hd upper x ⟨hx.1,hx.2.trans (min_le_right _ _)⟩ y
    ⟨hy.1,hy.2.trans (min_le_right _ _)⟩ (q x hx) (q y hy)
  change ‖(V x-V y,δ x-δ y)‖ ≤ _
  rw [Prod.norm_def,Lp.norm_def,eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
    ((e x hx).sub (e y hy))),Real.norm_eq_abs]
  exact (max_le ((ENNReal.toReal_mono ((f x hx).sub (f y hy)).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le l)).trans (le_add_of_nonneg_right (abs_nonneg _)))
    (le_add_of_nonneg_left lpNorm_nonneg)).trans H

end SparseLaw.Slope.Survival.Corner.Trial
