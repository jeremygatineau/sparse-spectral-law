module

public import SparseLaw.Slope.ConditionalJetUpdate
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! # Nonlinear contraction for boundary samples of one law -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet.Parameters
open Stationary.Tree AmplitudeEdge
variable (P : Parameters) {Y Z : Forest Label → ℝ} {w t : ℝ}

lemma two_terms {U V W : Forest Label → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (m : Measurable U) (u : MemLp V p P.env) (v : MemLp W p P.env) (a : 0 ≤ t)
    (e : ∀ᵐ z ∂P.env, |U z| ≤ |V z| + t*|W z|) :
    lpNorm U p P.env ≤ lpNorm V p P.env + t*lpNorm W p P.env := by
  have b := u.norm.add (v.norm.const_smul t)
  have k : ∀ᵐ z ∂P.env, ‖U z‖ ≤ ‖((fun x => ‖V x‖) + t • (fun x => ‖W x‖)) z‖ := by
    filter_upwards [e] with z hz
    exact hz.trans (le_abs_self _)
  refine (ENNReal.toReal_mono b.eLpNorm_ne_top (eLpNorm_mono_ae m.aestronglyMeasurable k)).trans ?_
  refine (lpNorm_add_le u.norm hp).trans ?_
  rw [lpNorm_const_smul,lpNorm_norm u.aestronglyMeasurable,lpNorm_norm v.aestronglyMeasurable,
    coe_nnNorm,Real.norm_eq_abs,abs_of_nonneg a]

def fee (D : ℝ≥0) (M : ℝ) := (budget D 4 2 + 1) * M^2

theorem nonlinear (D : ℝ≥0) (cap : 1 < (D:ℝ)) (M : ℝ) :
    ∃ τ > (0:ℝ), τ < 1 ∧ ∀ (P : Parameters), P.d ≤ D →
    ∀ w ∈ Icc (0:ℝ) (1/(8*D)), ∀ t, 0 ≤ t → t * fee D M ≤ τ →
    ∀ Y Z : Forest Label → ℝ, Measurable Y → Measurable Z →
      (∀ᵐ z ∂P.env, 0 ≤ Y z) → (∀ᵐ z ∂P.env, 0 ≤ Z z) →
      (∫ z, Y z ∂P.env) = (∫ z, Z z ∂P.env) →
      MemLp Y 4 P.env → MemLp Z 2 P.env → lpNorm Y 4 P.env ≤ M →
      lpNorm (P.iterate w t Y - P.iterate w t Z) 2 P.env ≤ (1-τ)*lpNorm (Y-Z) 2 P.env := by
  obtain ⟨θ,τ,_,p,b,u⟩ := direct D cap 0
  refine ⟨τ,p,by linarith,?_⟩
  intro Q hd x hx r hr small A B m n a c e i j v
  have q : 1 ≤ Q.d*(1-Q.s*x) := by
    have k := (purePower_bound Q.hd hd Q.hs Q.eq hx (le_refl 2)).1
    linarith only [k,Q.hd]
  have ai := i.mono_exponent (by norm_num : (2:ENNReal) ≤ 4)
  have k : MemLp (A-B) (2*0+2 : ℕ) Q.env := by simpa using ai.sub j
  have z : (∫ y, (A-B) y ∂Q.env) = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub (ai.integrable (by norm_num)) (j.integrable (by norm_num)),e,sub_self]
  have U := (update_mem Q.law (m.sub n) z k (Q.gain x)
    (Q.coefficient q _).int (lower_term hd q 0).1).comp_measurePreserving (root Q.law)
  have V := Q.cross_norm hd (by norm_num : 1 ≤ 2) m (m.sub n) (by simpa using i)
    (by simpa using k)
  have X := Q.two_terms (by norm_num : (1:ENNReal) ≤ 2)
    ((Q.iterate_meas m).sub (Q.iterate_meas n)) (by simpa using! U) (by simpa using! V.1)
    hr (Q.iteration_bound q hr a c)
  have H : lpNorm (update (Q.gain x) (A-B) ∘ split) 2 Q.env ≤
      (1-2*τ)*lpNorm (A-B) 2 Q.env := by
    simpa [weighted] using! u Q hd x hx _ (m.sub n) z k
  have C : lpNorm (cross A (A-B) ∘ split) 2 Q.env ≤ fee D M * lpNorm (A-B) 2 Q.env := by
    have h := budget_nn D 4 2
    have y : 0 ≤ lpNorm A 4 Q.env := lpNorm_nonneg
    have l : 0 ≤ lpNorm (A-B) 2 Q.env := lpNorm_nonneg
    unfold fee
    rw [mul_assoc]
    have K := V.2
    norm_num at K
    exact K.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ y v 2) l) (by positivity))
  refine X.trans ((add_le_add H (mul_le_mul_of_nonneg_left C hr)).trans ?_)
  rw [← mul_assoc r,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) lpNorm_nonneg

end SparseLaw.Slightly.ConditionalJet.Parameters
