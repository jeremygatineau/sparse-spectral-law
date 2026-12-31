module

public import SparseLaw.Slope.ConditionalJetWeights
public import SparseLaw.Tree.TwoType
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! # Independent labels on the surviving tree

One coordinate stores the entire triple of counts and length. The tail
stores both independent lists of children. In particular the first
count and the opposite count need not be independent.
-/
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet
open Stationary.Tree AmplitudeEdge

abbrev Label := ℕ × ℕ × ℕ

def split (w : Forest Label) := (w 0, readAt Nat.succ w)

variable (μ : Measure Label) [IsProbabilityMeasure μ]

theorem root : MeasurePreserving split (envMeasure μ) (μ.prod (envMeasure μ)) := by
  have h : IndepFun (fun w : Forest Label => w 0) (readAt Nat.succ) (envMeasure μ) :=
    (indep_readAt μ (f := fun _ => 0) (g := Nat.succ) fun _ j => (Nat.succ_ne_zero j).symm).comp
      (φ := fun v : Forest Label => v 0) (ψ := id) (measurable_pi_apply 0) measurable_id
  refine ⟨(measurable_pi_apply 0).prodMk (measurable_readAt _),?_⟩
  unfold split
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (measurable_readAt Nat.succ).aemeasurable).mp h,
    show (envMeasure μ).map (fun w => w 0) = μ from infinitePi_eval _ 0,
    (readAt_preserving μ Nat.succ_injective).map_eq]

variable {Y : Forest Label → ℝ}

theorem children (m : Measurable Y) (t : Bool) :
    iIndepFun (fun i w => Y (childAt t i w)) (envMeasure μ) ∧
    ∀ i, IdentDistrib (fun w => Y (childAt t i w)) Y (envMeasure μ) (envMeasure μ) := by
  have e : (envMeasure μ).map (fun w i => Y (childAt t i w)) =
      Measure.infinitePi (fun _ : ℕ => (envMeasure μ).map Y) := by
    change (envMeasure μ).map ((fun w i => Y (readAt (childIndex i) w)) ∘ readAt (sideIndex t)) = _
    rw [← Measure.map_map (show Measurable (fun w i => Y (readAt (childIndex i) w)) from measurable_pi_iff.mpr fun i => m.comp (measurable_readAt _))
      (measurable_readAt _),(readAt_preserving μ (sideIndex_injective t)).map_eq]
    exact map_blocks μ childIndex_injective m
  have mc (i) := m.comp (child_preserving μ t i).measurable
  refine ⟨indep_coordinates_of_map _ (measurable_pi_iff.mpr mc) e,fun i =>
    ⟨(mc i).aemeasurable,m.aemeasurable,?_⟩⟩
  change (envMeasure μ).map (Y ∘ childAt t i) = _
  rw [← Measure.map_map m (child_preserving μ t i).measurable,(child_preserving μ t i).map_eq]

def childSum (Y : Forest Label → ℝ) (t : Bool) (n : ℕ) (w : Forest Label) :=
  ∑ i ∈ range n, Y (childAt t i w)

theorem lists_independent (m : Measurable Y) (n l : ℕ) :
    IndepFun (childSum Y true n) (childSum Y false l) (envMeasure μ) := by
  let S (k : ℕ) (w : Forest Label) := ∑ i ∈ range k, Y (readAt (childIndex i) w)
  have h (k) : Measurable (S k) := Finset.measurable_fun_sum _ fun i _ =>
    m.comp (measurable_readAt _)
  exact (indep_sides μ true).comp (h n) (h l)

/-- Conditional even moment given the entire root label. -/
theorem conditional {j : ℕ} (m : Measurable Y)
    (h : MemLp Y (2*j+2 : ℕ) (envMeasure μ)) (z : (∫ w, Y w ∂envMeasure μ) = 0)
    (n : ℕ) (c : ℝ) :
    (∫ w, |c * childSum Y true n w|^(2*j+2) ∂envMeasure μ) ≤
      (c^(2*j+2) * n) * lpNorm Y (2*j+2 : ℕ) (envMeasure μ)^(2*j+2) +
      (c^(2*j+2) * (2^(2*j+2) * (n:ℝ)^(2*j+3))) * lpNorm Y (2*j : ℕ) (envMeasure μ)^(2*j+2) := by
  obtain ⟨ind,copies⟩ := children μ m true
  have a := fixed_even (fun i => m.comp (child_preserving μ true i).measurable)
    ind copies h z n
  have ev := (even_two_mul j).add even_two
  rw [lpNorm_pow (by omega : 2*j+2 ≠ 0) h.aestronglyMeasurable]
  simp_rw [ev.pow_abs,mul_pow]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left a (ev.pow_nonneg c)).trans_eq ?_
  ring

def update (c : Label → ℝ) (Y : Forest Label → ℝ) (u : Label × Forest Label) :=
  c u.1 * childSum Y true u.1.1 u.2

/-- Average over labels. The first integral is exactly the pure-power
coefficient, while the second only requires a count moment. -/
theorem label_bound {j : ℕ} (m : Measurable Y)
    (h : MemLp Y (2*j+2 : ℕ) (envMeasure μ)) (z : (∫ w, Y w ∂envMeasure μ) = 0)
    (c : Label → ℝ)
    (h₁ : Integrable (fun l => c l^(2*j+2) * l.1) μ)
    (h₂ : Integrable (fun l => c l^(2*j+2) * (2^(2*j+2) * (l.1:ℝ)^(2*j+3))) μ)
    (out : MemLp (update c Y) (2*j+2 : ℕ) (μ.prod (envMeasure μ))) :
    lpNorm (update c Y ∘ split) (2*j+2 : ℕ) (envMeasure μ)^(2*j+2) ≤
      (∫ l, c l^(2*j+2) * l.1 ∂μ) * lpNorm Y (2*j+2 : ℕ) (envMeasure μ)^(2*j+2) +
      (∫ l, c l^(2*j+2) * (2^(2*j+2) * (l.1:ℝ)^(2*j+3)) ∂μ) *
        lpNorm Y (2*j : ℕ) (envMeasure μ)^(2*j+2) := by
  have i : Integrable (fun u => |update c Y u|^(2*j+2)) (μ.prod (envMeasure μ)) :=
    out.integrable_norm_pow (by omega)
  rw [← toReal_eLpNorm,eLpNorm_comp_measurePreserving out.aestronglyMeasurable (root μ),
    toReal_eLpNorm,lpNorm_pow (by omega : 2*j+2 ≠ 0) out.aestronglyMeasurable,integral_prod _ i,
    ← integral_mul_const,← integral_mul_const,← integral_add (h₁.mul_const _) (h₂.mul_const _)]
  exact integral_mono i.integral_prod_left ((h₁.mul_const _).add (h₂.mul_const _))
    fun l => conditional μ m h z l.1 (c l)


/-- Uniform contraction of the direct child sum on the common label
space. The moment assumptions are on the count and length labels. -/
theorem direct_contraction {D : ℝ} (hD : 1 < D) (n : ℕ) (M : ℕ → ℝ) (pos : ∀ j, 0 ≤ M j) :
    ∃ θ τ : ℝ, 0 < θ ∧ 0 < τ ∧ 0 < 1-2*τ ∧
    ∀ {d s w : ℝ}, 1 < d → d ≤ D → 0 < s → s = 1 - Real.exp (-(d*s)) →
      w ∈ Set.Icc 0 (1/(8*D)) → ∀ (ν : Measure Label) [IsProbabilityMeasure ν]
      (c : Label → ℝ) (Z : Forest Label → ℝ), Measurable Z → (∫ z, Z z ∂envMeasure ν) = 0 →
      (∀ j ≤ n,
        MemLp Z (2*j+2 : ℕ) (envMeasure ν) ∧
        MemLp (update c Z) (2*j+2 : ℕ) (ν.prod (envMeasure ν)) ∧
        Integrable (fun l => c l^(2*j+2) * l.1) ν ∧
        Integrable (fun l => c l^(2*j+2) * (2^(2*j+2) * (l.1:ℝ)^(2*j+3))) ν ∧
        (∫ l, c l^(2*j+2) * l.1 ∂ν) = purePower (2*j+2) d s w ∧
        (∫ l, c l^(2*j+2) * (2^(2*j+2) * (l.1:ℝ)^(2*j+3)) ∂ν) ≤ M j^(2*j+2)) →
      weighted θ n (fun p => lpNorm (update c Z ∘ split) p (envMeasure ν)) ≤
        (1-2*τ) * weighted θ n (fun p => lpNorm Z p (envMeasure ν)) := by
  obtain ⟨θ,τ,p,t,h,k⟩ := contraction hD n M pos
  refine ⟨θ,τ,p,t,h,?_⟩
  intro d s w hd cap hs eq hw ν prob c Z m z data
  apply k hd cap hs eq hw _ _ (fun _ => lpNorm_nonneg) (by simp)
  intro j hj
  obtain ⟨f,o,u,v,a,b⟩ := data j hj
  have E := label_bound ν m f z c u v o
  rw [a] at E
  refine E.trans (add_le_add le_rfl ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right b (pow_nonneg lpNorm_nonneg _)

end SparseLaw.Slightly.ConditionalJet
