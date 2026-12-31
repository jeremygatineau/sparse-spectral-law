module

public import SparseLaw.Slope.Transition
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The weighted maximum principle for stationary Poisson inputs

The change to the probability transition is the harmonic transform.
Its drift weight is dW/H so that the lower bound one holds at every
positive mark. The transformation cancels H also at a vanishing
opposite input, where the coefficient itself is zero.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Base
local notation "E" => ENNReal.ofReal

variable (b : Base) {M t : ℝ}

def D (M t : ℝ) := b.d*W M t/(b.h t).toReal
lemma D_meas (M : ℝ) : Measurable (b.D M) :=
  (show Measurable (fun x => (b.d:ℝ)*W M x) by unfold W; fun_prop).div b.hm.ennreal_toReal

lemma D_low (hm : 0 ≤ M) (ht : 0 < t) : 1 ≤ b.D M t := by
  have p := ENNReal.toReal_pos (b.hp ht).ne' (b.hf ht.le)
  rw [D,le_div_iff₀ p,one_mul]
  exact (ENNReal.toReal_le_of_le_ofReal b.d.coe_nonneg (H_bound b.dp b.law.nonneg ht.le)).trans
    (le_mul_of_one_le_right b.d.coe_nonneg (W_bounds hm ht.le).1)

lemma expectation (t : ℝ) {f : ℝ × ℝ → ℝ≥0∞} (m : Measurable f) :
    (∫⁻ z, f z ∂b.P t) = (b.h t)⁻¹ * ∫⁻ z,
      b.left t z * f (b.plus t z) + b.right t z * f (b.minus t z) ∂b.pair := by
  have l : Measurable (fun z => f (b.plus t z)) := m.comp (b.mp t)
  have r : Measurable (fun z => f (b.minus t z)) := m.comp (b.mm t)
  rw [P,lintegral_smul_measure,smul_eq_mul,lintegral_add_measure,
    lintegral_map m (b.mp _),lintegral_map m (b.mm _),
    lintegral_withDensity_eq_lintegral_mul _ (b.ml _) l,
    lintegral_withDensity_eq_lintegral_mul _ (b.mr _) r,
    ← lintegral_add_left ((b.ml _).mul l)]
  rfl

private lemma cancel (hm : 0 ≤ M) {x w : ℝ} (hx : 0 < x) (hw : 0 ≤ w) :
    E (b.d*w) * b.h x * E (b.D M x) = E ((b.d:ℝ)^2 * (w * W M x)) := by
  have p := ENNReal.toReal_pos (b.hp hx).ne' (b.hf hx.le)
  have y := zero_le_one.trans (W_bounds hm hx.le).1
  have hd := b.dp
  rw [D,mul_assoc,ENNReal.ofReal_div_of_pos p,ENNReal.ofReal_toReal (b.hf hx.le),
    ENNReal.mul_div_cancel (b.hp hx).ne' (b.hf hx.le),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private lemma combine (hm : 0 ≤ M) (ht : 0 < t) :
    ∀ᵐ z ∂b.pair, b.left t z * E (b.D M (b.plus t z).1) + b.right t z * E (b.D M (b.minus t z).1)
      = E ((b.d:ℝ)^2 * kernelW b.d b.q M t z.1 z.2) := by
  have hd := b.dp
  have hq := b.hq
  filter_upwards [b.nn] with z hz
  obtain ⟨i,j⟩ := hz
  obtain ⟨l,r,-⟩ := weights hd hq zero_le_one i j ht
  have a : 0 < A b.d b.q 1 z.1 z.2 t := by unfold A Q V; positivity
  have u : 0 ≤ B b.d b.q 1 z.1 z.2 t := by unfold B Q V; positivity
  have x := zero_le_one.trans (W_bounds hm a.le).1
  have y := zero_le_one.trans (W_bounds hm u).1
  simp only [left,right,plus,minus,kernelW]
  rw [b.cancel hm a l.le,mul_add ((b.d:ℝ)^2),ENNReal.ofReal_add (by positivity) (by positivity)]
  rcases j.eq_or_lt with e|k
  · simp [cross,← e]
  · rw [b.cancel hm (by unfold B Q V; positivity) r]

theorem transformed_drift (hm : 0 ≤ M) (ht : 0 < t) :
    Integrable (fun z => b.D M z.1) (b.P t) ∧
      (∫ z, b.D M z.1 ∂b.P t) = b.d * b.KW M t / (b.h t).toReal := by
  have m : Measurable (fun z : ℝ × ℝ => b.D M z.1) := (b.D_meas M).comp measurable_fst
  have n : 0 ≤ᵐ[b.P t] (fun z => b.D M z.1) :=
    (b.states ht).mono fun _ h => zero_le_one.trans (b.D_low hm h.1)
  have w : Integrable (fun z => kernelW b.d b.q M t z.1 z.2) b.pair :=
    .of_bound (b.k_meas M t).aestronglyMeasurable _ (b.k_bound hm ht)
  have j := w.const_mul ((b.d:ℝ)^2)
  have g : 0 ≤ᵐ[b.pair] (fun z => (b.d:ℝ)^2 * kernelW b.d b.q M t z.1 z.2) :=
    b.nn.mono fun _ h => mul_nonneg (sq_nonneg _) (kernelW_bounds b.dp b.hq h.1 h.2 ht hm).1
  have e : (∫⁻ z, E (b.D M z.1) ∂b.P t) =
      (b.h t)⁻¹ * E (b.d*b.KW M t) := by
    rw [b.expectation t m.ennreal_ofReal,lintegral_congr_ae (b.combine hm ht),
      ← ofReal_integral_eq_lintegral_ofReal j g, integral_const_mul,KW,sq,mul_assoc]
  refine ⟨⟨m.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal n).mpr ?_⟩,?_⟩
  · rw [e]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (b.hp ht)) ENNReal.ofReal_lt_top
  · have y : 0 ≤ b.d*b.KW M t := by
      rw [KW,← mul_assoc,← sq,← integral_const_mul]
      exact integral_nonneg_of_ae g
    rw [integral_eq_lintegral_of_nonneg_ae n m.aestronglyMeasurable,e,
      ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal y,div_eq_inv_mul]

/-- No drift, support or probability assumption remains on the chain. -/
theorem chain : ∃ (K : ResponseChain) (M : ℝ), 0 < M ∧ K.P = b.P ∧ K.W = b.D M := by
  obtain ⟨M,m,θ,gap,l,lp,u,lu,w⟩ := b.drift
  obtain ⟨a,ap,p⟩ := b.support
  refine ⟨⟨b.P,b.D M,Icc l u,1,a,b.d,θ,one_pos,ap,b.dp,isCompact_Icc,
    nonempty_Icc.mpr lu,fun _ h => lp.trans_le h.1,fun _ => b.probability,
    fun _ => b.states,p,fun _ => b.D_low m.le,gap,?_⟩,M,m,rfl,rfl⟩
  intro x hx out
  obtain ⟨i,e⟩ := b.transformed_drift m.le hx
  refine ⟨i,?_⟩
  rw [e,D,← mul_div_assoc, mul_left_comm θ]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (w _ hx out) b.dp.le)
    ENNReal.toReal_nonneg

end SparseLaw.Slope.LogInsert.Base
