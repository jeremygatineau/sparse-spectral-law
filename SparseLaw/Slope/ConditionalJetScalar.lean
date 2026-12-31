module

public import SparseLaw.Slope.ConditionalJetTame
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! # The scalar unknown of the cleared equation

Take means before clearing any more factors. The gain times the
centered numerator sum has mean zero even at the first anchor.
-/
open MeasureTheory Filter Set Finset
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet
open Stationary.Tree Parameters AmplitudeEdge

lemma force_zero (P : Parameters) {w : ℝ} {Z : Ω → ℝ} (m : Measurable Z)
    (i : Integrable Z P.env) (z : (∫ y, Z y ∂P.env) = 0)
    (f : Integrable (P.forceAt w Z) P.env) :
    (∫ y, P.forceAt w Z y ∂P.env) = 0 := by
  have u := measurable_update m (P.gain w)
  have a : Integrable (update (P.gain w) Z) (P.law.prod P.env) := by
    rw [← (root P.law).map_eq,integrable_map_measure u.aestronglyMeasurable
      (root P.law).aemeasurable]
    exact f
  have c := (children P.law m true).2
  have h (j) := (c j).integrable_iff.mpr i
  have e (j) := (c j).integral_eq.trans z
  simp only [forceAt,Function.comp_apply,env]
  rw [← integral_map (root P.law).aemeasurable u.aestronglyMeasurable,
    (root P.law).map_eq,integral_prod _ a]
  simp only [update,childSum,integral_const_mul,integral_finsetSum _ (fun j _ => h j),e,
    sum_const_zero,mul_zero,integral_zero]

def perturb (a b c Z : Ω → ℝ) (y : Ω) :=
  a y * Z y + b y * sumAt false Z y + c y * sumAt true Z y

def Equation (P : Parameters) (w t : ℝ) (a b c G f Z : Ω → ℝ) (ρ : ℝ) :=
  ∀ᵐ y ∂P.env, Z y + t*perturb a b c Z y + ρ*G y = P.forceAt w Z y + f y

variable {P : Parameters} {D : ℝ≥0} {w t ρ : ℝ} {a b c G f Z : Ω → ℝ}

lemma l1_two {V U : Ω → ℝ} (m : MemLp V (2:ℕ) P.env) (n : MemLp U (2:ℕ) P.env) :
    Integrable (fun y => V y*U y) P.env ∧
    |∫ y, V y*U y ∂P.env| ≤ lpNorm V (2:ℕ) P.env * lpNorm U (2:ℕ) P.env := by
  obtain ⟨h,e⟩ := product_bound (p := 1) m n
  have v := abs_moment_le h (le_refl 1)
  simp only [pow_one] at v
  exact ⟨h.integrable (by simp),v.trans e⟩

lemma scalar (cap : P.d ≤ D) (u : 0 ≤ t)
    (m : Measurable Z) (i : MemLp Z (2:ℕ) P.env) (z : (∫ y, Z y ∂P.env) = 0)
    (A : MemLp a (2:ℕ) P.env) (B : MemLp b (2:ℕ) P.env) (C : MemLp c (2:ℕ) P.env)
    (g : Integrable G P.env) (l : (1:ℝ)/4 ≤ ∫ y, G y ∂P.env)
    (h : MemLp f (2:ℕ) P.env) (e : Equation P w t a b c G f Z ρ) :
    let N := fun U => lpNorm U (2:ℕ) P.env
    |ρ| ≤ 4*(N f + t*((N a + N b*(sideCost D false 2+1) +
      N c*(sideCost D true 2+1))*N Z)) := by
  intro N
  have V := P.sum_norm cap (by norm_num : 1 ≤ 2) true m i
  have U := P.sum_norm cap (by norm_num : 1 ≤ 2) false m i
  obtain ⟨ia,ha⟩ := l1_two A i
  obtain ⟨ib,hb⟩ := l1_two B U.1
  obtain ⟨ic,hc⟩ := l1_two C V.1
  have ip : Integrable (perturb a b c Z) P.env := (ia.add ib).add ic
  have iz := i.integrable (by norm_num)
  have jf := h.integrable (by norm_num)
  have eg : Integrable (P.forceAt w Z) P.env :=
    (((iz.add (ip.const_mul t)).add (g.const_mul ρ)).sub jf).congr
      (e.mono fun y hy => sub_eq_iff_eq_add.mpr hy)
  have k := integral_congr_ae e
  rw [integral_add (show Integrable (fun y => Z y + t*perturb a b c Z y) P.env from iz.add (ip.const_mul t)) (g.const_mul ρ),integral_add iz (ip.const_mul t),
    integral_const_mul,integral_const_mul,integral_add eg jf,force_zero P m iz z eg,z,zero_add,zero_add] at k
  have f₁ : |∫ y, f y ∂P.env| ≤ N f := by
    simpa only [pow_one] using abs_moment_le h (by omega : 1 ≤ 2)
  have p : |∫ y, perturb a b c Z y ∂P.env| ≤
      (N a + N b*(sideCost D false 2+1) + N c*(sideCost D true 2+1))*N Z := by
    unfold perturb
    rw [integral_add (show Integrable (fun y => a y*Z y + b y*sumAt false Z y) P.env from ia.add ib) ic,integral_add ia ib]
    refine (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add ha (hb.trans (mul_le_mul_of_nonneg_left U.2 lpNorm_nonneg))))
      (hc.trans (mul_le_mul_of_nonneg_left V.2 lpNorm_nonneg))).trans_eq ?_)
    unfold N
    ring
  have r := abs_sub (∫ y, f y ∂P.env) (t * ∫ y, perturb a b c Z y ∂P.env)
  rw [show (∫ y, f y ∂P.env) - _ = ρ * ∫ y, G y ∂P.env from sub_eq_iff_eq_add'.mpr k.symm,
    abs_mul,abs_mul,abs_of_nonneg u,abs_of_nonneg (by linarith : 0 ≤ ∫ y, G y ∂P.env)] at r
  linarith only [r,mul_le_mul_of_nonneg_left l (abs_nonneg ρ),f₁,mul_le_mul_of_nonneg_left p u]

end SparseLaw.Slightly.ConditionalJet
