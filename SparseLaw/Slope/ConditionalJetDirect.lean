module

public import SparseLaw.Slope.ConditionalJetCountBounds
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The direct part of the surviving-tree contraction, uniformly in degree -/
open MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet
open Stationary.Tree AmplitudeEdge Parameters

lemma measurable_update {Y : Forest Label → ℝ} (m : Measurable Y) (c : Label → ℝ) :
    Measurable (update c Y) := by
  apply measurable_from_prod_countable_right
  intro l
  exact (Finset.measurable_fun_sum (range l.1) fun i _ => m.comp
    ((measurable_readAt (childIndex i)).comp (measurable_readAt (sideIndex true)))).const_mul (c l)

lemma update_mem (ν : Measure Label) [IsProbabilityMeasure ν] {Y : Forest Label → ℝ}
    (m : Measurable Y) (z : (∫ w, Y w ∂envMeasure ν) = 0)
    {j : ℕ} (h : MemLp Y (2*j+2 : ℕ) (envMeasure ν)) (c : Label → ℝ)
    (a : Integrable (fun l => c l^(2*j+2) * l.1) ν)
    (b : Integrable (fun l => c l^(2*j+2) * (2^(2*j+2) * (l.1:ℝ)^(2*j+3))) ν) :
    MemLp (update c Y) (2*j+2 : ℕ) (ν.prod (envMeasure ν)) := by
  have p : 2*j+2 ≠ 0 := by omega
  refine memLp_of_pow p (measurable_update m c)
    ((integrable_prod_iff (((show Measurable (fun u => |update c Y u|^(2*j+2)) by have := measurable_update m c; fun_prop)).aestronglyMeasurable)).mpr
      ⟨.of_forall fun l => ?_,?_⟩)
  · have s : MemLp (childSum Y true l.1) (2*j+2 : ℕ) (envMeasure ν) :=
      memLp_finsetSum _ fun i _ => ((children ν m true).2 i).memLp_iff.mpr h
    exact (s.const_mul (c l)).integrable_norm_pow p
  let M (k : ℕ) := lpNorm Y k (envMeasure ν)^(2*j+2)
  refine ((a.mul_const (M (2*j+2))).add (b.mul_const (M (2*j)))).mono'
    (measurable_of_countable _).aestronglyMeasurable (.of_forall fun l => ?_)
  simp only [Real.norm_eq_abs,abs_pow,abs_abs]
  rw [abs_of_nonneg (integral_nonneg fun _ => by positivity)]
  exact conditional ν m h z l.1 (c l)

def cost (D : ℝ≥0) (j : ℕ) := 1 + 2^(2*j+2) * budget D (2*j+3) 0

lemma cost_ge (D : ℝ≥0) (j : ℕ) : 1 ≤ cost D j :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (budget_nn _ _ _))

lemma lower_term {D : ℝ≥0} {P : Parameters} (h : P.d ≤ D) {w : ℝ}
    (q : 1 ≤ P.d*(1-P.s*w)) (j : ℕ) :
    let f := fun l => P.gain w l^(2*j+2) * (2^(2*j+2) * (l.1:ℝ)^(2*j+3))
    Integrable f P.law ∧ (∫ l, f l ∂P.law) ≤ cost D j^(2*j+2) := by
  intro f
  have t := P.count_moments h (2*j+3) 0
  simp only [pow_zero,mul_one] at t
  have p := zero_lt_one.trans_le q
  have g (l) : f l ≤ 2^(2*j+2) * (l.1:ℝ)^(2*j+3) :=
    mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by unfold gain; positivity)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ q)))
  have i := t.1.const_mul ((2:ℝ)^(2*j+2))
  have u : Integrable f P.law := i.mono' (measurable_of_countable _).aestronglyMeasurable
    (.of_forall fun l => by rw [Real.norm_eq_abs,abs_of_nonneg (by unfold f gain; positivity)]; exact g l)
  refine ⟨u,(integral_mono u i g).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left t.2 (by positivity)).trans
    ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (cost_ge D j) (by omega : 2*j+2 ≠ 0)))

/-- No assumed label moments or output integrability. The same weight and
contraction margin work for every degree in (1,D] and every small width. -/
theorem direct (D : ℝ≥0) (cap : 1 < (D:ℝ)) (n : ℕ) :
    ∃ θ τ : ℝ, 0 < θ ∧ 0 < τ ∧ 0 < 1-2*τ ∧
    ∀ (P : Parameters), P.d ≤ D → ∀ w ∈ Icc (0:ℝ) (1/(8*D)),
    ∀ Z : Forest Label → ℝ, Measurable Z → (∫ z, Z z ∂envMeasure P.law) = 0 →
    MemLp Z (2*n+2 : ℕ) (envMeasure P.law) →
      weighted θ n (fun p => lpNorm (update (P.gain w) Z ∘ split) p (envMeasure P.law)) ≤
        (1-2*τ) * weighted θ n (fun p => lpNorm Z p (envMeasure P.law)) := by
  obtain ⟨θ,τ,p,t,h,k⟩ := direct_contraction cap n (cost D)
    (fun j => zero_le_one.trans (cost_ge D j))
  refine ⟨θ,τ,p,t,h,?_⟩
  intro P hd w hw Z m z mem
  have u := (purePower_bound P.hd hd P.hs P.eq hw (le_refl 2)).1
  have q : 1 ≤ P.d*(1-P.s*w) := by linarith only [u,P.hd]
  apply k P.hd hd P.hs P.eq hw P.law (P.gain w) Z m z
  intro j hj
  have l := mem.mono_exponent (by exact_mod_cast (by omega : 2*j+2 ≤ 2*n+2) :
    ((2*j+2 : ℕ) : ENNReal) ≤ (2*n+2 : ℕ))
  have a := P.coefficient q (2*j+2)
  have b := lower_term hd q j
  exact ⟨l,update_mem P.law m z l _ a.int b.1,a.int,b.1,a.eq,b.2⟩

end SparseLaw.Slightly.ConditionalJet
