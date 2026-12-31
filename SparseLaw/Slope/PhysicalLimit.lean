module

public import SparseLaw.Slope.PositiveLaw
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The physical limit at every fixed degree

The positive-width law is continuous on the quadrant. A different
selection at the same boundary point would force the image of every
small half-ball to meet a small sphere inside the isolation neighbourhood.
Any selection from the sphere contradicts isolation.
-/
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Stationary Stationary.Tree
variable {d : ℝ≥0} {q : ℝ}

lemma subfield (hd : 1 < (d:ℝ)) (hq : q ∈ Ioo (0:ℝ) 1) {z : ℕ → ℝ × ℝ}
    (h : ∀ n, z n ∈ quadrant) (Z : Tendsto z atTop (𝓝 (q,0))) :
    ∃ a : RealLaw, Candidate d q a ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => fieldLaw (zero_lt_one.trans hd) (z (φ n))) atTop (𝓝 (pm a)) := by
  obtain ⟨a,φ,hφ,L,F,nz⟩ := select hd hq (fun n => (h n).1) Z.fst_nhds
    (fun n => (h n).2) Z.snd_nhds
  exact ⟨a,⟨F,nz⟩,φ,hφ,L.congr fun n => Subtype.ext (field_eq _ (h _)).symm⟩

def Selected (d : ℝ≥0) (hd : 1 < (d:ℝ)) (q : ℝ) (a : RealLaw) :=
  Candidate d q a ∧ Tendsto (fieldLaw (zero_lt_one.trans hd)) (𝓝[quadrant] (q,0)) (𝓝 (pm a))

theorem selected (hd : 1 < (d:ℝ)) (hq : q ∈ Ioo (0:ℝ) 1) :
    ∃ a : RealLaw, Selected d hd q a := by
  let _ := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure ℝ)
  let f := fieldLaw (zero_lt_one.trans hd)
  let x := (q,(0:ℝ))
  let z (n : ℕ) : ℝ × ℝ := (q,1/((n:ℝ)+1))
  have h n : z n ∈ quadrant := ⟨hq.1,show 0 < 1/((n:ℝ)+1) by positivity⟩
  have Z : Tendsto z atTop (𝓝 x) := tendsto_const_nhds.prodMk_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨a,A,φ,hφ,L⟩ := subfield hd hq h Z
  refine ⟨a,A,?_⟩
  obtain ⟨r,p,R⟩ := Metric.mem_nhds_iff.mp (isolated hd hq.1 A)
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  by_contra! bad
  let t := min (r/2) ε
  have tp : 0 < t := lt_min (half_pos p) e
  let S := {w | dist (f w) (pm a) = t ∧ w ∈ quadrant}
  have m : x ∈ closure S := by
    refine Metric.mem_closure_iff.mpr fun δ l => ?_
    obtain ⟨n,i,j⟩ := (((Z.comp hφ.tendsto_atTop).eventually (Metric.ball_mem_nhds x l)).and
      (Metric.tendsto_nhds.mp L _ tp)).exists
    obtain ⟨w,⟨k,c⟩,g⟩ := (((frequently_nhdsWithin_iff.mp bad).and_eventually
      (Metric.ball_mem_nhds x l))).exists
    have conn : IsPreconnected (Metric.ball x δ ∩ quadrant) :=
      ((convex_ball x δ).inter ((convex_Ioi (0:ℝ)).prod (convex_Ioi (0:ℝ)))).isPreconnected
    have cont : ContinuousOn (fun v => dist (f v) (pm a)) (Metric.ball x δ ∩ quadrant) :=
      continuous_dist.comp_continuousOn (((field_cont (zero_lt_one.trans hd)).mono inter_subset_right).prodMk continuousOn_const)
    obtain ⟨v,⟨i',j'⟩,e'⟩ := conn.intermediate_value
      (show z (φ n) ∈ Metric.ball x δ ∩ quadrant from ⟨i,h _⟩)
      (show w ∈ Metric.ball x δ ∩ quadrant from ⟨g,c⟩) cont
      (show t ∈ Icc _ _ from ⟨j.le,(min_le_right _ _).trans k⟩)
    exact ⟨v,⟨e',j'⟩,by rw [dist_comm]; exact i'⟩
  obtain ⟨w,hg,G⟩ := mem_closure_iff_seq_limit.mp m
  obtain ⟨b,B,ψ,_,M⟩ := subfield hd hq (fun n => (hg n).2) G
  have j : dist (pm b) (pm a) = t :=
    tendsto_nhds_unique (M.dist tendsto_const_nhds)
      (tendsto_const_nhds.congr fun n => (hg (ψ n)).1.symm)
  have v : pm b ∈ Metric.ball (pm a) r := j.trans_lt ((min_le_left _ _).trans_lt (half_lt_self p))
  have E : pm b = pm a := R v b rfl B
  rw [E,dist_self] at j
  exact tp.ne j

end SparseLaw.Slope.Survival
