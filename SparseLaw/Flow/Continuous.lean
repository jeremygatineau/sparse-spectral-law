module

public import SparseLaw.Flow.ContinuousPair

@[expose] public section


/-! # Continuity away from zero

Bracket any positive squared radius by continuity points of the monotone
radial CDF. Their oscillation tends to zero by the comparison on the
Poisson tree. The weak limit is in the original adjacency units. -/
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.Flow
open MatrixEdge SpectralEdge

variable {d : ℝ≥0} {μ : Measure ℂ} [IsProbabilityMeasure μ]

/-- The normalized squared-radius CDF is continuous at every positive argument. -/
theorem radial_continuous (hd : 1 < (d:ℝ)) (hw : ModelEdge.Weak d μ)
    {x : ℝ} (hx : 0 < x) : ContinuousAt (radial d μ) x := by
  have M : Monotone (radial d μ) := (model hd hw).mono
  have D : Dense {y | ContinuousAt (radial d μ) y} := by
    simpa only [compl_ofPred,not_not] using M.countable_not_continuousAt.dense_compl ℝ
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨ρ,hρ,H⟩ := continuity_pairs hd hw (half_pos hx) (show 0 < x+1 by linarith) he
  have L : ContinuousAt log x := continuousAt_log hx.ne'
  have U : ∀ᶠ y in 𝓝 x, y ∈ Ioo (x/2) (x+1) ∧ dist (log y) (log x) < ρ/2 :=
    (show ∀ᶠ y in 𝓝 x, y ∈ Ioo (x/2) (x+1) from isOpen_Ioo.mem_nhds
      ⟨by linarith,by linarith⟩).and (Metric.tendsto_nhds.mp L (ρ/2) (by positivity))
  have near {I : Set ℝ} (o : IsOpen I) (h : x ∈ closure I) :
      ∃ y, y ∈ I ∧ ContinuousAt (radial d μ) y ∧ y ∈ Ioo (x/2) (x+1) ∧ dist (log y) (log x) < ρ/2 := by
    have : (𝓝[I ∩ {y | ContinuousAt (radial d μ) y}] x).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (closure_minimal (D.open_subset_closure_inter o) isClosed_closure h)
    obtain ⟨y,⟨i,c⟩,a,b⟩ := ((show ∀ᶠ y in 𝓝[I ∩ {y | ContinuousAt (radial d μ) y}] x,
      y ∈ I ∩ {y | ContinuousAt (radial d μ) y} from self_mem_nhdsWithin).and
      (U.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨y,i,c,a,b⟩
  obtain ⟨q,(a : x < q),cq,⟨_,u⟩,b⟩ := near isOpen_Ioi (closure_Ioi x ▸ self_mem_Ici)
  obtain ⟨r,(c : r < x),cr,⟨l,_⟩,e⟩ := near isOpen_Iio (closure_Iio x ▸ self_mem_Iic)
  have h := H q r l.le (c.trans a).le u.le (by
    rw [← Real.dist_eq]; linarith [dist_triangle_right (log q) (log r) (log x)]) cq cr
  filter_upwards [Ioo_mem_nhds c a] with y ⟨i,j⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [M i.le,M j.le,M a.le,M c.le]

/-- No positive circle centered at the origin has mass, in raw radius. -/
theorem circle_null (hd : 1 < (d:ℝ)) (hw : ModelEdge.Weak d μ) {r : ℝ} (hr : 0 < r) :
    μ {z : ℂ | ‖z‖ = r} = 0 := by
  let x := r^2/(d:ℝ)
  have dp := zero_lt_one.trans hd
  have C := radial_continuous hd hw (show 0 < x by unfold x; positivity)
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  have L : Tendsto (fun y => radial d μ x - radial d μ y) (𝓝[<] x) (𝓝 0) := by
    simpa using (C.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio x))).const_sub (radial d μ x)
  refine le_antisymm (ge_of_tendsto L ?_) measureReal_nonneg
  filter_upwards [self_mem_nhdsWithin] with y (h : y < x)
  rw [radial_eq dp,radial_eq dp,← measureReal_sdiff
    (show {z : ℂ | ‖z‖^2/(d:ℝ) ≤ y} ⊆ {z : ℂ | ‖z‖^2/(d:ℝ) ≤ x} from
      fun _ hz => le_trans hz h.le) (measurableSet_le (by fun_prop) measurable_const)]
  exact measureReal_mono (fun z hz => by
    change ‖z‖ = r at hz
    simp only [Set.mem_sdiff,mem_ofPred_eq,hz]
    exact ⟨le_rfl,h.not_ge⟩)

/-- Both assertions for the chosen Bernoulli limiting law. -/
theorem radial_continuous_circle_null (hd : 1 < (d:ℝ)) :
    (∀ q, 0 < q → ContinuousAt (radial d (spectralLaw hd)) q) ∧
    (∀ r, 0 < r → spectralLaw hd {z : ℂ | ‖z‖ = r} = 0) :=
  ⟨fun _ => radial_continuous hd (spectralWeak hd),fun _ => circle_null hd (spectralWeak hd)⟩

end SparseLaw.Flow
