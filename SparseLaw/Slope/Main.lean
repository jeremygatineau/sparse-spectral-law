module

public import SparseLaw.Slope.Band
public import SparseLaw.Slope.Planar

@[expose] public section


/-! # The outer part of the radial regularity question

The derivative is locally Hölder in the squared normalized radius. On
each compact subinterval it has a strictly positive lower bound. The law
in `Weak` is the limit in adjacency units, so the planar statement uses
its image under division by the square root of the degree. -/
noncomputable section
namespace SparseLaw.Slope
open MeasureTheory Filter Topology Set MatrixEdge PlanarEdge
open scoped NNReal

variable {d : ℝ≥0} {ν : Measure ℂ} [IsProbabilityMeasure ν]
  (hd : 1 < (d:ℝ)) (hw : SpectralEdge.ModelEdge.Weak d ν)
include hd hw

/-- Compact-interval constants, including a rate for secants at positive width. -/
theorem radial_band {l u : ℝ} (hl : 1/(d:ℝ) < l) (hlu : l ≤ u) (hu : u < 1) :
    Nonempty (Band d l u (radial d ν)) :=
  band hd hl hlu hu (fun _ hp =>
    Flow.regularized_limit hd hw hp (Flow.radial_continuous hd hw hp))

/-- The two-sided derivative inside the disk has the same interior limit
as the one-sided edge density. No derivative at the edge is asserted. -/
theorem slope_at_edge :
    Tendsto (deriv (radial d ν)) (𝓝[<] 1) (𝓝 (1-1/(d:ℝ))) := by
  obtain ⟨r,hr,_,f,cf,_,f1,df,_⟩ := radial_data hd hw
  rw [← f1]
  apply (cf.continuousWithinAt (x := 1) (s := Iio 1)).tendsto.congr'
  filter_upwards [Ioo_mem_nhdsLT (show 1-r < 1 by linarith)] with q hq
  exact ((df q (Ioo_subset_Icc_self hq)).hasDerivAt (Icc_mem_nhds hq.1 hq.2)).deriv.symm

/-- Positive continuous radial density throughout the open outer band,
and the corresponding planar measure identity. -/
theorem outer_density :
    (∀ q ∈ Ioo (1/(d:ℝ)) 1,
      HasDerivAt (radial d ν) (deriv (radial d ν) q) q ∧ 0 < deriv (radial d ν) q) ∧
    ContinuousOn (deriv (radial d ν)) (Ioo (1/(d:ℝ)) 1) ∧
    (normalized d ν).restrict {z | 1/(d:ℝ) < ‖z‖^2} =
      (volume.restrict {z : ℂ | 1/(d:ℝ) < ‖z‖^2 ∧ ‖z‖^2 ≤ 1}).withDensity
        (fun z => ENNReal.ofReal (deriv (radial d ν) (‖z‖^2) / Real.pi)) := by
  have atPoint (q : ℝ) (h : q ∈ Ioo (1/(d:ℝ)) 1) :
      HasDerivAt (radial d ν) (deriv (radial d ν) q) q ∧ 0 < deriv (radial d ν) q ∧
      ContinuousAt (deriv (radial d ν)) q := by
    obtain ⟨l,hl,lq⟩ := exists_between h.1
    obtain ⟨u,qu,hu⟩ := exists_between h.2
    obtain ⟨B⟩ := radial_band hd hw hl (lq.trans qu).le hu
    have mem : q ∈ Icc l u := ⟨lq.le,qu.le⟩
    exact ⟨B.derivAt q mem, B.ap.trans_le (B.lower q mem),
      (B.cont q mem).continuousAt (Icc_mem_nhds lq qu)⟩
  exact ⟨fun q h => ⟨(atPoint q h).1,(atPoint q h).2.1⟩,
    fun q h => (atPoint q h).2.2.continuousWithinAt,
    planar hd hw (fun q h => (atPoint q h).1) (fun q h => (atPoint q h).2.1)⟩

/-- The lower bound extends to a half-open interval ending at the unit circle. -/
theorem lower_to_edge {l : ℝ} (hl : 1/(d:ℝ) < l) (lt : l < 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ q ∈ Ico l 1, a ≤ deriv (radial d ν) q := by
  have h : 0 < 1-1/(d:ℝ) := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hd)).mpr hd)
  let k := (1-1/(d:ℝ))/2
  have pk : 0 < k := half_pos h
  obtain ⟨t, ht, ctrl⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    ((slope_at_edge hd hw).eventually (le_mem_nhds (half_lt_self h)))
  let u := max l t
  have lu : l ≤ u := le_max_left _ _
  obtain ⟨B⟩ := radial_band hd hw hl lu (max_lt lt ht)
  refine ⟨min B.a k,lt_min B.ap pk,?_⟩
  intro q hq
  rcases le_total q u with ql | qr
  · exact (min_le_left _ _).trans (B.lower q ⟨hq.1,ql⟩)
  · exact (min_le_right _ _).trans (ctrl ⟨(le_max_right _ _).trans qr,hq.2⟩)

/-- Both usual estimates on any compact price interval above the cycle circle.
The Hölder exponent can depend on the interval and the fixed degree. -/
theorem radial_bounds {l u : ℝ} (hl : 1/(d:ℝ) < l) (hlu : l ≤ u) (hu : u < 1) :
    ∃ a M α : ℝ, 0 < a ∧ 0 < M ∧ 0 < α ∧
      (∀ q ∈ Ico l 1, a ≤ deriv (radial d ν) q) ∧
      ∀ q ∈ Icc l u, ∀ t ∈ Icc l u,
        |deriv (radial d ν) t - deriv (radial d ν) q| ≤ M*|t-q|^α := by
  obtain ⟨B⟩ := radial_band hd hw hl hlu hu
  obtain ⟨M,pM,h⟩ := B.holder_standard
  obtain ⟨a,pa,p⟩ := lower_to_edge hd hw hl (hlu.trans_lt hu)
  exact ⟨a,M,B.α,pa,pM,B.αp,p,h⟩

end SparseLaw.Slope
