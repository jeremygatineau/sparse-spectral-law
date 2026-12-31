module

public import SparseLaw.Slope.HarmonicChain
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The actual signed and unsigned equations on bounded log tests

The harmonic transform gives an exact intertwining of both equations.
The tests need not extend to marks zero or infinity.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Base
local notation "E" => ENNReal.ofReal
variable (b : Base) {M t : ℝ}

lemma h_real (ht : 0 < t) : 0 < (b.h t).toReal :=
  ENNReal.toReal_pos (b.hp ht).ne' (b.hf ht.le)

private lemma h_dom (ht : 0 < t) :
    ∀ᵐ y ∂b.a.law, 0 ≤ kernel b.d t y ∧ ‖kernel b.d t y‖ ≤ (b.d:ℝ) := by
  have d := b.dp
  filter_upwards [b.law.nonneg] with y hy
  unfold kernel
  refine ⟨by positivity,?_⟩
  rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  field_simp
  nlinarith [mul_nonneg ht.le hy]

lemma h_cont : ContinuousOn (fun t => (b.h t).toReal) (Ioi 0) := by
  have m t : Measurable (kernel b.d t) := by unfold kernel; fun_prop
  have e (x : ℝ) (hx : 0 < x) : (∫ y, kernel b.d x y ∂b.a.law) = (b.h x).toReal :=
    integral_eq_lintegral_of_nonneg_ae ((b.h_dom hx).mono fun _ h => h.1)
      (m _).aestronglyMeasurable
  intro t (ht : 0 < t)
  have hd := b.dp
  have T : Tendsto (fun x => ∫ y, kernel b.d x y ∂b.a.law) (𝓝[Ioi 0] t)
      (𝓝 (∫ y, kernel b.d t y ∂b.a.law)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (b.d:ℝ))
      (.of_forall fun _ => (m _).aestronglyMeasurable)
      (eventually_mem_nhdsWithin.mono fun x hx =>
        (b.h_dom hx).mono fun _ h => h.2) (integrable_const _) ?_
    filter_upwards [b.law.nonneg] with y hy
    exact (show ContinuousAt (fun x => kernel b.d x y) t by unfold kernel; fun_prop
      (disch := positivity)).tendsto.mono_left nhdsWithin_le_nhds
  rw [e _ ht] at T
  exact (T.congr' (eventually_mem_nhdsWithin.mono e))

def R (f : ℝ →ᵇ ℝ) (t : ℝ) := f (Real.log t)/(b.h t).toReal

lemma R_cont (f : ℝ →ᵇ ℝ) : ContinuousOn (b.R f) (Ioi 0) :=
  (f.continuous.comp_continuousOn (Real.continuousOn_log.mono
    (fun x h => (show 0 < x from h).ne'))).div b.h_cont fun _ ht => (b.h_real ht).ne'

lemma growth (f : ℝ →ᵇ ℝ) (hm : 0 ≤ M) (ht : 0 < t) :
    |b.R f t| ≤ ‖f‖ * b.D M t := by
  rw [R,D,abs_div,abs_of_pos (b.h_real ht),← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((f.norm_coe_le_norm _).trans
    (le_mul_of_one_le_right (norm_nonneg _) (one_le_mul_of_one_le_of_one_le b.hd.le
      (W_bounds hm ht.le).1))) (b.h_real ht).le

def factor (signed : Bool) (x : ℝ) := if signed then x else 1

def L (signed : Bool) (f : ℝ →ᵇ ℝ) (t : ℝ) :=
  ∫ z, b.d*same b.d b.q 1 z.1 z.2 t * f (Real.log (b.plus t z).1) +
    b.d*cross b.d b.q 1 z.1 z.2 t * (factor signed (-1)*f (Real.log (b.minus t z).1)) ∂b.pair

lemma R_meas (f : ℝ →ᵇ ℝ) : Measurable (b.R f) :=
  (f.continuous.measurable.comp Real.measurable_log).div b.hm.ennreal_toReal

lemma R_int (f : ℝ →ᵇ ℝ) (ht : 0 < t) (s : Bool) :
    Integrable (fun z => factor s z.2 * b.R f z.1) (b.P t) := by
  have m : Measurable (fun z : ℝ × ℝ => factor s z.2 * b.R f z.1) := by
    cases s <;> simp only [factor, Bool.false_eq_true,↓reduceIte,one_mul] <;>
      first | exact (b.R_meas f).comp measurable_fst | exact measurable_snd.mul ((b.R_meas f).comp measurable_fst)
  refine ((b.transformed_drift zero_le_one ht).1.const_mul ‖f‖).mono' m.aestronglyMeasurable ?_
  filter_upwards [b.states ht] with z h
  have e : |factor s z.2| = 1 := by cases s <;> simp [factor,h.2]
  rw [Real.norm_eq_abs,abs_mul,e,one_mul]
  exact b.growth f zero_le_one h.1

lemma integral_P (ht : 0 < t) {f : ℝ × ℝ → ℝ} (m : Measurable f) (i : Integrable f (b.P t)) :
    (∫ z, f z ∂b.P t) = (b.h t).toReal⁻¹ * ∫ z,
      (b.left t z).toReal * f (b.plus t z) + (b.right t z).toReal * f (b.minus t z) ∂b.pair := by
  have hd := b.dp
  have hq := b.hq
  have l : ∀ᵐ z ∂b.pair, b.left t z < ∞ := by
    filter_upwards [b.nn] with z hz
    obtain ⟨x,y⟩ := hz
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_top_iff_ne_top.mpr (b.hf (by unfold plus A Q V; dsimp; positivity)))
  have r : ∀ᵐ z ∂b.pair, b.right t z < ∞ := by
    filter_upwards [b.nn] with z hz
    obtain ⟨x,y⟩ := hz
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_top_iff_ne_top.mpr (b.hf (by unfold minus B Q V; dsimp; positivity)))
  rw [P,integrable_inv_smul_measure (b.hp ht).ne' (b.hf ht.le), integrable_add_measure] at i
  have l' := (integrable_withDensity_iff_integrable_smul' (b.ml t) l).mp
    ((integrable_map_measure m.aestronglyMeasurable (b.mp t).aemeasurable).mp i.1)
  have r' := (integrable_withDensity_iff_integrable_smul' (b.mr t) r).mp
    ((integrable_map_measure m.aestronglyMeasurable (b.mm t).aemeasurable).mp i.2)
  simp only [smul_eq_mul,Function.comp_def] at l' r'
  rw [P,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,integral_add_measure i.1 i.2,
    integral_map (b.mp t).aemeasurable m.aestronglyMeasurable,
    integral_map (b.mm t).aemeasurable m.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (b.ml _) l,
    integral_withDensity_eq_integral_toReal_smul (b.mr _) r,
    integral_add l' r']
  rfl

theorem intertwine (ht : 0 < t) (f : ℝ →ᵇ ℝ) (s : Bool) :
    (∫ z, factor s z.2 * b.R f z.1 ∂b.P t) = (b.h t).toReal⁻¹ * b.L s f t := by
  have m : Measurable (fun z : ℝ × ℝ => factor s z.2 * b.R f z.1) := by
    have m : Measurable (factor s) := by cases s; exact measurable_const; exact measurable_id
    exact (m.comp measurable_snd).mul ((b.R_meas f).comp measurable_fst)
  rw [b.integral_P ht m (b.R_int f ht s)]
  congr 1
  apply integral_congr_ae
  have hd := b.dp
  have hq := b.hq
  filter_upwards [b.nn] with z hz
  obtain ⟨x,y⟩ := hz
  obtain ⟨l,r,-⟩ := weights hd hq zero_le_one x y ht
  have p := b.h_real (show 0 < (b.plus t z).1 by unfold plus A Q V; dsimp; positivity)
  simp only [left,right,ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_pos hd l).le,
    ENNReal.toReal_ofReal (mul_nonneg hd.le r),R]
  apply congrArg₂ (· + ·)
  · rw [show factor s (b.plus t z).2 = 1 by cases s <;> rfl]
    field_simp
  · rcases y.eq_or_lt with eq|v
    · simp [cross,← eq]
    have p' := b.h_real (show 0 < (b.minus t z).1 by unfold minus B Q V; dsimp; positivity)
    rw [show (b.minus t z).2 = -1 from rfl]
    field_simp

lemma R_integrable (ht : 0 < t) (f : ℝ →ᵇ ℝ) :
    Integrable (fun z => b.R f z.1) (b.P t) := by
  simpa only [factor,Bool.false_eq_true,↓reduceIte,one_mul] using b.R_int f ht false

/-- Injectivity on bounded continuous tests on the entire log axis. -/
theorem signed {γ : ℝ} (hg : γ ∈ Icc (0:ℝ) 1) (f : ℝ →ᵇ ℝ)
    (eq : ∀ t > 0, f (Real.log t) = γ*b.L true f t) : f = 0 := by
  obtain ⟨K,M,hM,pk,w⟩ := b.chain
  have h := K.signed hg (b.R_cont f) ⟨‖f‖,by rw [w]; exact fun _ => b.growth f hM.le⟩
  have zero : ∀ t > 0, b.R f t = 0 := by
    apply h
    rw [pk]
    intro t ht
    refine ⟨b.R_integrable ht f,?_⟩
    have e := b.intertwine ht f true
    simp only [factor,↓reduceIte] at e
    rw [e,R,eq t ht]
    ring
  ext x
  have h := zero _ (Real.exp_pos x)
  rw [R,Real.log_exp,div_eq_zero_iff] at h
  exact h.resolve_right (b.h_real (Real.exp_pos x)).ne'

/-- The positive equation gives precisely multiples of H. -/
theorem unsigned (f : ℝ →ᵇ ℝ) (eq : ∀ t > 0, f (Real.log t) = b.L false f t) :
    ∃ c : ℝ, ∀ t > 0, f (Real.log t) = c*(b.h t).toReal := by
  obtain ⟨K,M,hM,pk,w⟩ := b.chain
  have h := K.unsigned (b.R_cont f) ⟨‖f‖,by rw [w]; exact fun _ => b.growth f hM.le⟩
  rw [pk] at h
  obtain ⟨c,hc⟩ := h (by
    intro t ht
    refine ⟨b.R_integrable ht f,?_⟩
    have e := b.intertwine ht f false
    simp only [factor,Bool.false_eq_true,↓reduceIte,one_mul] at e
    rw [e,R,eq t ht,div_eq_inv_mul])
  exact ⟨c,fun t ht => (div_eq_iff (b.h_real ht).ne').mp (hc t ht)⟩

end SparseLaw.Slope.LogInsert.Base
