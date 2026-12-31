module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import SparseLaw.Slightly.Conditional

@[expose] public section


/-! # The law of the deficit conditional on a nonzero point

G/2 is a continuous distribution function on [0,∞). Convergence of the distribution
functions on half-open intervals gives weak convergence to its probability measure. -/
open MeasureTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slightly
open SpectralEdge MatrixEdge

/-- The limiting distribution function on the whole line. -/
def halfG (x : ℝ) : ℝ := if x ≤ 0 then 0 else G x/2

lemma halfG_mono : Monotone halfG := by
  intro x y h
  unfold halfG
  split_ifs with a b b
  · exact le_rfl
  · exact (half_pos (G_pos (not_le.1 b))).le
  · exact absurd (h.trans b) a
  · exact div_le_div_of_nonneg_right (G_mono (not_le.1 a) (not_le.1 b) h) two_pos.le

lemma halfG_cont : Continuous halfG := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with h | rfl | h
  · exact continuousAt_const.congr (Filter.EventuallyEq.symm ((gt_mem_nhds h).mono fun y k => ite_eq_left k.le))
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · exact continuousWithinAt_const.congr (fun y k => ite_eq_left k) (ite_eq_left le_rfl)
    · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, show halfG 0 = 0 from ite_eq_left le_rfl]
      exact conditional_endpoints.1.congr' (eventually_mem_nhdsWithin.mono fun y k =>
        (ite_eq_right (not_le.2 k)).symm)
  · exact ((G_cont.continuousAt (Ioi_mem_nhds h)).div_const 2).congr
      (Filter.EventuallyEq.symm ((lt_mem_nhds h).mono fun y k => ite_eq_right (not_le.2 k)))

/-- The probability measure on [0,∞) with distribution function G/2. -/
def deficitLaw : Measure ℝ :=
  (StieltjesFunction.mk halfG halfG_mono fun _ => halfG_cont.continuousWithinAt).measure

instance : IsProbabilityMeasure deficitLaw := by
  refine StieltjesFunction.isProbabilityMeasure _ ?_ ?_
  · exact tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun x h => (ite_eq_left h).symm)
  · exact conditional_endpoints.2.congr' ((eventually_gt_atTop 0).mono fun x h =>
      (ite_eq_right (not_le.2 h)).symm)

lemma deficitLaw_Ico {a b : ℝ} (h : a ≤ b) : deficitLaw.real (Ico a b) = halfG b - halfG a := by
  rw [measureReal_def, deficitLaw, StieltjesFunction.measure_Ico]
  change (ENNReal.ofReal (Function.leftLim halfG b - Function.leftLim halfG a)).toReal = _
  rw [halfG_cont.continuousWithinAt.leftLim_eq, halfG_cont.continuousWithinAt.leftLim_eq,
    ENNReal.toReal_ofReal (sub_nonneg.2 (halfG_mono h))]

/-- The distribution function of the limit is G/2 at every positive point. -/
theorem deficitLaw_Icc {x : ℝ} (hx : 0 < x) : deficitLaw.real (Icc 0 x) = G x/2 := by
  rw [measureReal_def, deficitLaw, StieltjesFunction.measure_Icc]
  change (ENNReal.ofReal (halfG x - Function.leftLim halfG 0)).toReal = _
  rw [halfG_cont.continuousWithinAt.leftLim_eq, show halfG 0 = 0 from ite_eq_left le_rfl,
    show halfG x = G x/2 from ite_eq_right (not_le.2 hx), sub_zero,
    ENNReal.toReal_ofReal (half_pos (G_pos hx)).le]

variable {μ : ℝ≥0 → Measure ℂ} [∀ d, IsProbabilityMeasure (μ d)]

/-- The law of the rescaled deficit (1 - |w|²)/ε conditional on w ≠ 0, where w = z/√d. -/
def deficit (μ : ℝ≥0 → Measure ℂ) (ε : ℝ) : Measure ℝ :=
  (ProbabilityTheory.cond (μ (1+ε).toNNReal) ({0}ᶜ : Set ℂ)).map
    fun z => (1-‖z‖^2/((1+ε).toNNReal:ℝ))/ε

/-- **Convergence in law of the deficit.** -/
theorem conditional_law (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d)) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun ε => ∫ x, f x ∂deficit μ ε) (𝓝[>] 0) (𝓝 (∫ x, f x ∂deficitLaw)) := by
  have m (ε : ℝ) : Measurable fun z : ℂ => (1-‖z‖^2/((1+ε).toNNReal:ℝ))/ε := by fun_prop
  have pr : ∀ᶠ ε in 𝓝[>] (0:ℝ), IsProbabilityMeasure (deficit μ ε) := by
    filter_upwards [conditional_mass_pos hμ] with ε h
    have : IsProbabilityMeasure (ProbabilityTheory.cond (μ (1+ε).toNNReal) ({0}ᶜ : Set ℂ)) := by
      refine ProbabilityTheory.cond_isProbabilityMeasure fun z => h.ne' ?_
      rw [← probReal_compl_eq_one_sub (measurableSet_singleton (0:ℂ)), measureReal_def, z]; rfl
    exact (Measure.isProbabilityMeasure_map_iff (m ε).aemeasurable).2 this
  classical
  let P (ε : ℝ) : ProbabilityMeasure ℝ :=
    if h : IsProbabilityMeasure (deficit μ ε) then ⟨deficit μ ε,h⟩ else ⟨deficitLaw,inferInstance⟩
  have eP : ∀ᶠ ε in 𝓝[>] (0:ℝ), (P ε : Measure ℝ) = deficit μ ε := pr.mono fun ε h => by
    rw [show P ε = ⟨deficit μ ε,h⟩ from dite_eq_left h]; rfl
  have pos {x : ℝ} (hx : 0 < x) :
      Tendsto (fun ε => (P ε : Measure ℝ).real (Iio x)) (𝓝[>] 0) (𝓝 (G x/2)) := by
    refine (conditional_cdf hμ hx).congr' (eP.mono fun ε h => ?_)
    change _ = (P ε : Measure ℝ).real (Iio x)
    rw [h, deficit, map_measureReal_apply (m ε) measurableSet_Iio]; rfl
  have all (x : ℝ) : Tendsto (fun ε => (P ε : Measure ℝ).real (Iio x)) (𝓝[>] 0) (𝓝 (halfG x)) := by
    rcases lt_or_ge 0 x with h | h
    · rw [halfG, ite_eq_right (not_le.2 h)]; exact pos h
    rw [halfG, ite_eq_left h]
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun _ => ha.trans_le measureReal_nonneg,
      fun a ha => ?_⟩
    obtain ⟨y,k,hy⟩ := ((conditional_endpoints.1.eventually (gt_mem_nhds ha)).and
      self_mem_nhdsWithin).exists
    exact ((pos hy).eventually (gt_mem_nhds k)).mono fun ε l =>
      (measureReal_mono (Iio_subset_Iio (h.trans (mem_Ioi.1 hy).le))).trans_lt l
  have L : Tendsto P (𝓝[>] 0) (𝓝 ⟨deficitLaw,inferInstance⟩) := by
    refine (isPiSystem_Ico (id : ℝ → ℝ) id).tendsto_probabilityMeasure_of_tendsto_of_mem ?_ ?_ ?_
    · rintro _ ⟨a,b,-,rfl⟩; exact measurableSet_Ico
    · intro u hu x hx
      obtain ⟨a,b,h,k⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hu.mem_nhds hx)
      obtain ⟨c,ac,cx⟩ := exists_between h.1
      exact ⟨Ico c b, ⟨c,b,cx.trans h.2,rfl⟩, Ico_mem_nhds cx h.2,
        fun y hy => k ⟨ac.trans_le hy.1,hy.2⟩⟩
    · rintro _ ⟨a,b,h,rfl⟩
      have h : a < b := h
      rw [← NNReal.tendsto_coe]
      change Tendsto (fun ε => (P ε : Measure ℝ).real (Ico a b)) _ (𝓝 (deficitLaw.real (Ico a b)))
      rw [deficitLaw_Ico h.le]
      refine ((all b).sub (all a)).congr fun ε => ?_
      rw [← measureReal_sdiff (Iio_subset_Iio h.le) measurableSet_Iio, Iio_sdiff_Iio]
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 L f).congr'
    (eP.mono fun ε h => by rw [h])

end SparseLaw.Slightly
