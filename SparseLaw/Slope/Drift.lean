module

public import SparseLaw.Slope.Ends
public import SparseLaw.Slope.Thin

@[expose] public section


/-! # Drift for the positive majorant at a full stationary law

The unshortened lists have empty active side with probability χ.
At zero only the empty same side contributes. At infinity an empty
opposite side gives weight 1+M and all other lists give weight one.
-/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
open PoissonLaw Stationary Survival

structure Base where
  d : ℝ≥0
  q : ℝ
  a : RealLaw
  hd : 1 < (d:ℝ)
  hq : 0 < q
  law : Fixed d q 0 a.law
  nz : a.law ≠ Measure.dirac 0

namespace Base
variable (b : Base)
def inputs := (mixture b.d 0 b.a).law
def pair := b.inputs.prod b.inputs

instance : IsProbabilityMeasure b.inputs := (mixture b.d 0 b.a).prob
instance : IsProbabilityMeasure b.pair := by unfold pair; infer_instance

lemma dp : 0 < (b.d:ℝ) := zero_lt_one.trans b.hd

lemma nn : ∀ᵐ z ∂b.pair, 0 ≤ z.1 ∧ 0 ≤ z.2 := by
  have h : ∀ᵐ u ∂b.inputs, 0 ≤ u := input_nn b.d le_rfl b.law.nonneg
  exact (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)

lemma gap : b.d * b.inputs.real {0} < 1 := by
  obtain ⟨s,z,h⟩ := split_exists b.law.nonneg b.nz
  have l := (Slightly.extinction_margin b.hd h.pos (h.survival b.law b.dp b.hq)).1
  rw [inputs,measureReal_def,input_atom b.law b.hq,h.atom,ENNReal.toReal_ofReal (sub_nonneg.mpr h.le)]
  exact l

def KW (M t : ℝ) := (b.d:ℝ) * ∫ z, kernelW b.d b.q M t z.1 z.2 ∂b.pair

lemma k_meas (M t : ℝ) : Measurable (fun z : ℝ × ℝ => kernelW b.d b.q M t z.1 z.2) := by
  unfold kernelW W same cross A B Q V
  fun_prop

lemma k_bound {M t : ℝ} (hm : 0 ≤ M) (ht : 0 < t) :
    ∀ᵐ z ∂b.pair, ‖kernelW b.d b.q M t z.1 z.2‖ ≤ 1+M := by
  filter_upwards [b.nn] with z hz
  have k := kernelW_bounds b.dp b.hq hz.1 hz.2 ht hm
  exact (Real.norm_of_nonneg k.1).trans_le k.2

theorem lower_end {M : ℝ} (hm : 0 ≤ M) :
    Tendsto (b.KW M) (𝓝[>] 0) (𝓝 (b.d*b.inputs.real {0})) := by
  let A := ({0} : Set ℝ) ×ˢ (univ : Set ℝ)
  have e : (∫ z, A.indicator (1 : ℝ × ℝ → ℝ) z ∂b.pair) = b.inputs.real {0} := by
    rw [integral_indicator_one (by unfold A; measurability),pair]
    unfold A
    rw [measureReal_prod_prod,
      probReal_univ,mul_one]
  rw [← e]
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence (fun _ => 1+M)
    (.of_forall fun t => (b.k_meas M t).aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono fun t h => b.k_bound hm h) (integrable_const _) ?_)
  filter_upwards [b.nn] with z hz
  simpa [indicator,A] using kernelW_zero b.dp b.hq hz.1 hz.2 M

theorem upper_end {M : ℝ} (hm : 0 ≤ M) :
    Tendsto (b.KW M) atTop (𝓝 (b.d*(1+M*b.inputs.real {0}))) := by
  let A := (univ : Set ℝ) ×ˢ ({0} : Set ℝ)
  have m : MeasurableSet A := by unfold A; measurability
  have e : (∫ z, 1+M*A.indicator (1 : ℝ × ℝ → ℝ) z ∂b.pair) = 1+M*b.inputs.real {0} := by
    have j : Integrable (fun z => M*A.indicator (1 : ℝ × ℝ → ℝ) z) b.pair :=
      ((integrable_const (1:ℝ)).indicator m).const_mul M
    rw [integral_add (integrable_const _) j,
      integral_const_mul,integral_indicator_one m,integral_const,pair]
    unfold A
    rw [measureReal_prod_prod,
      probReal_univ,probReal_univ,one_mul,one_smul]
  rw [← e]
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence (fun _ => 1+M)
    (.of_forall fun t => (b.k_meas M t).aestronglyMeasurable)
    ((eventually_gt_atTop (0:ℝ)).mono fun t h => b.k_bound hm h) (integrable_const _) ?_)
  filter_upwards [b.nn] with z hz
  have eq : (if z.2 = 0 then 1+M else 1) = 1+M*A.indicator (1 : ℝ × ℝ → ℝ) z := by
    by_cases h : z.2 = 0 <;> simp [A,h]
  rw [← eq]
  exact kernelW_top b.dp b.hq hz.1 hz.2 M

/-- The first weight estimate at the stationary law for all interior prices. -/
theorem drift :
    ∃ M > 0, ∃ θ ∈ Ico (0:ℝ) 1, ∃ l > 0, ∃ u ≥ l,
      ∀ t > 0, t ∉ Icc l u → b.KW M t ≤ θ*W M t := by
  have gap := b.gap
  have pos := sub_pos.mpr gap
  let M := (b.d:ℝ)/(1-b.d*b.inputs.real {0})
  have mp := div_pos b.dp pos
  have id : M*(1-b.d*b.inputs.real {0}) = (b.d:ℝ) := div_mul_cancel₀ _ pos.ne'
  have m0 : 0 < M := mp
  have top : b.d*(1+M*b.inputs.real {0})/(1+M) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith only [id])
  obtain ⟨θ,hθ,θ1⟩ := exists_between (max_lt gap top)
  obtain ⟨lo,hi⟩ := max_lt_iff.mp hθ
  have θ0 : 0 ≤ θ := (mul_nonneg b.dp.le measureReal_nonneg).trans lo.le
  have L : Tendsto (fun t => θ*W M t - b.KW M t) (𝓝[>] 0)
      (𝓝 (θ-b.d*b.inputs.real {0})) := by
    simpa only [W_zero,mul_one] using
      (((W_cont le_rfl M).continuousWithinAt (s := Ioi 0)).tendsto.const_mul θ).sub (b.lower_end m0.le)
  have U := ((W_top M).const_mul θ).sub (b.upper_end m0.le)
  obtain ⟨l,lp,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (L.eventually (lt_mem_nhds (sub_pos.mpr lo)))
  obtain ⟨u,hu⟩ := eventually_atTop.mp (U.eventually
    (lt_mem_nhds (sub_pos.mpr ((div_lt_iff₀ (by positivity)).mp hi))))
  refine ⟨M,m0,θ,⟨θ0,θ1⟩,l,lp,max l u,le_max_left _ _,?_⟩
  intro t ht out
  rcases not_and_or.mp out with a|a
  · exact (sub_pos.mp (h ⟨ht,lt_of_not_ge a⟩)).le
  · exact (sub_pos.mp (hu t ((le_max_right l u).trans (not_le.mp a).le))).le

end Base
end SparseLaw.Slope.LogInsert
