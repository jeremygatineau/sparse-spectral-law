module

public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.Order.LeftRightLim

@[expose] public section


/-! Bounds for a monotone function extend across its jumps.

A monotone function is continuous outside a countable set, so its continuity points are dense. If a
continuous bound |M - P| ≤ R holds at the continuity points in an interval, it holds at every x in
the interval: compare M x with M y at continuity points y → x from the right and from the left.
This is used to pass from the continuity points of the radial distribution function to all
radii. -/
namespace SparseLaw.Curvature
open Filter Set Topology

/-- A continuous error bound at the continuity points of a monotone function holds everywhere. -/
theorem extend_bound {M P R : ℝ → ℝ} (hm : Monotone M)
    (hp : Continuous P) (hr : Continuous R) {ε : ℝ}
    (bound : ∀ x ∈ Ioo 0 ε, ContinuousAt M x → |M x - P x| ≤ R x)
    {x : ℝ} (hx : x ∈ Ioo 0 ε) : |M x - P x| ≤ R x := by
  have dense : Dense {y | ContinuousAt M y} := by
    simpa only [compl_ofPred, not_not] using hm.countable_not_continuousAt.dense_compl ℝ
  -- the continuity points in an open set with x in its closure
  have near {I : Set ℝ} (hI : IsOpen I) (h : x ∈ closure I) :
      (𝓝[I ∩ {y | ContinuousAt M y}] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (closure_minimal (dense.open_subset_closure_inter hI) isClosed_closure h)
  have ev (I : Set ℝ) : ∀ᶠ y in 𝓝[I ∩ {y | ContinuousAt M y}] x, y ∈ I ∧ |M y - P y| ≤ R y := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx)] with y h k
      using ⟨h.1, bound y k h.2⟩
  have right := near isOpen_Ioi (closure_Ioi x ▸ self_mem_Ici)
  have left := near isOpen_Iio (closure_Iio x ▸ self_mem_Iic)
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_comm]
  constructor
  · refine ge_of_tendsto ((hp.add hr).continuousWithinAt (s := Ioi x ∩ {y | ContinuousAt M y})) ?_
    exact (ev (Ioi x)).mono fun y h => (hm h.1.le).trans
      (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp h.2).1)
  · refine le_of_tendsto ((hp.sub hr).continuousWithinAt (s := Iio x ∩ {y | ContinuousAt M y})) ?_
    exact (ev (Iio x)).mono fun y h => (sub_le_comm.mp (abs_sub_le_iff.mp h.2).2).trans (hm h.1.le)

end SparseLaw.Curvature
