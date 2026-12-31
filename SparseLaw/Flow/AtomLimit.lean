module

public import SparseLaw.Flow.WidthOrder
public import SparseLaw.Edge.Matrix
public import Mathlib.Probability.CDF
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! The order of limits is important. First take a small positive continuity
point of the squared radial CDF, then take the regularizer small enough for
both the CDF error and the expected monomer to be small. -/
open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped NNReal
noncomputable section
namespace SparseLaw.Flow
open Stationary Stationary.Tree MatrixEdge SpectralEdge
variable {d : ℝ≥0} {μ : Measure ℂ} [IsProbabilityMeasure μ] {q η ε : ℝ}

lemma radial_at_zero (hd : 0 < (d:ℝ)) :
    Tendsto (radial d μ) (𝓝[>] 0) (𝓝 (μ.real {0})) := by
  let g := fun z : ℂ => ‖z‖^2 / (d:ℝ)
  have m : Measurable g := by unfold g; fun_prop
  have : IsProbabilityMeasure (μ.map g) := ⟨by rw [Measure.map_apply m MeasurableSet.univ]; simp⟩
  have e : radial d μ = cdf (μ.map g) := by
    funext t; rw [radial_eq hd, cdf_eq_real, map_measureReal_apply m measurableSet_Iic]; rfl
  have z : radial d μ 0 = μ.real {0} := by
    rw [radial_eq hd]
    congr 1
    ext u
    simp only [mem_ofPred_eq, mem_singleton_iff, div_le_iff₀ hd, zero_mul]
    exact ⟨fun h => norm_eq_zero.mp (by nlinarith [norm_nonneg u]), by rintro rfl; simp⟩
  rw [← z, e]
  exact ((cdf (μ.map g)).right_continuous 0).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

lemma small_q (hd : 1 < (d:ℝ)) (hw : ModelEdge.Weak d μ) (hε : 0 < ε) :
    ∃ q, 0 < q ∧ log q < 0 ∧ ContinuousAt (radial d μ) q ∧
      |radial d μ q - μ.real {0}| < ε ∧ (d+3+log d) < ε*(-log q) := by
  have hm : Monotone (radial d μ) := (model hd hw).mono
  have dense : Dense {y | ContinuousAt (radial d μ) y} := by
    simpa only [compl_ofPred, not_not] using hm.countable_not_continuousAt.dense_compl ℝ
  let A := Ioi (0:ℝ) ∩ {y | ContinuousAt (radial d μ) y}
  have : (𝓝[A] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (closure_minimal (dense.open_subset_closure_inter isOpen_Ioi) isClosed_closure
      (by rw [closure_Ioi]; exact self_mem_Ici))
  have h : 𝓝[A] 0 ≤ 𝓝[>] (0:ℝ) := nhdsWithin_mono _ inter_subset_left
  obtain ⟨q,hq,hc,hl,hb⟩ := ((show ∀ᶠ y in 𝓝[A] 0, y ∈ A from self_mem_nhdsWithin).and
    (((Metric.tendsto_nhds.mp (radial_at_zero (μ := μ) (zero_lt_one.trans hd)) ε hε).and
      ((tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0)).and
        (tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (-(d+3+log d)/ε))))).filter_mono h)).exists
  exact ⟨q,hq.1,hl,hq.2,by rwa [Real.dist_eq] at hc, by linarith [(lt_div_iff₀ hε).mp hb]⟩

lemma regularized_limit (hd : 1 < (d:ℝ)) (hw : ModelEdge.Weak d μ) (hq : 0 < q)
    (hc : ContinuousAt (radial d μ) q) :
    Tendsto (regularized d q) (𝓝[>] 0) (𝓝 (radial d μ q)) := by
  apply ((model hd hw).convergence q hq hc).congr'
  filter_upwards [self_mem_nhdsWithin] with η he
  exact (model hd hw).toFamily.regularized_eq (zero_lt_one.trans hd) hq he

/-- The all-diagonal competitor forces the mean monomer to vanish. -/
lemma monomer_small (hd : 1 < (d:ℝ)) (hq : 0 < q) (hl : log q < 0) (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), (∫ w, η*full d q η (stationary d q η) w ∂roots d) < ε := by
  filter_upwards [self_mem_nhdsWithin, tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0),
    tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot ((log q-(d+3+log d))/(2*ε)))]
    with η he hn hb
  have hp : 0 < η := he
  have H := compare hd hq hp (diagonal_flow d)
  simp only [integral_const, probReal_univ,one_smul] at H
  have r : 0 ≤ regularized d q η := by
    rw [← integral_diag (zero_lt_one.trans hd) hq hp]
    exact integral_nonneg_of_ae ((stationary_solution (zero_lt_one.trans hd) hq hp).diag_mem.mono
      fun _ h => h.1.le)
  by_contra! h
  nlinarith [(lt_div_iff₀ (by positivity : 0 < 2*ε)).mp hb,
    mul_nonpos_of_nonneg_of_nonpos r hl.le, mul_le_mul_of_nonpos_right h hn.le]

/-- The slope inequality alone bounds the expected diagonal from below. -/
lemma atom_le_of_compare (hd : 1 < (d:ℝ)) (hw : ModelEdge.Weak d μ) {t : ℝ}
    (H : ∀ {q η : ℝ}, 0 < q → 0 < η →
      (t - regularized d q η)*log q +
      (-2)*(∫ w, η*full d q η (stationary d q η) w ∂roots d)*log η ≤ d+3+log d) :
    μ.real {0} ≤ t := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨q,hq,hl,hc,ha,hb⟩ := small_q hd hw (show 0 < ε/3 by positivity)
  obtain ⟨η,he,hn,hr⟩ := ((show ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y from self_mem_nhdsWithin).and
    ((tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0)).and
      (Metric.tendsto_nhds.mp (regularized_limit hd hw hq hc) (ε/3) (by positivity)))).exists
  have hp : 0 < η := he
  rw [Real.dist_eq] at hr
  have a := integral_nonneg_of_ae (((stationary_solution (zero_lt_one.trans hd) hq hp).monomer hp).mono
    fun _ h => h.1)
  have H := H hq hp
  by_contra! k
  have h : t - regularized d q η ≤ -(ε/3) := by
    linarith [(abs_lt.mp hr).1,(abs_lt.mp ha).1]
  linarith [mul_le_mul_of_nonpos_right h hl.le, mul_nonpos_of_nonneg_of_nonpos a hn.le]

/-- Every competing flow leaves at least the spectral atom on the diagonal. -/
theorem atom_le_diagonal (hd : 1 < (d:ℝ)) (hw : ModelEdge.Weak d μ)
    {s : Star → ℝ} {f : Edge → ℝ} (F : IsFlow d s f) :
    μ.real {0} ≤ ∫ w, s w ∂roots d := by
  exact atom_le_of_compare hd hw fun hq he => compare hd hq he F

end SparseLaw.Flow
