module

public import SparseLaw.Slope.CriticalSlope
public import SparseLaw.Slope.JointDerivative
public import SparseLaw.Slope.WindowSecant

@[expose] public section


/-! # Continuous extension of the interior slopes along the positive face -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly
open SpectralEdge Slope.Survival

def openWindow := {z : ℝ × ℝ | 1 < z.1 ∧ 0 < z.2 ∧ (z.1-1)*z.2 < 1}

def firstSlope (μ : ℝ≥0 → Measure ℂ) (z : ℝ × ℝ) :=
  derivWithin (fun y => radialWindow μ (z.1,y)) (Ici 0) z.2

def extendedSlope (μ : ℝ≥0 → Measure ℂ) := extendFrom openWindow (firstSlope μ)

lemma vertical_inside {x : ℝ} (p : 0 < x) :
    Tendsto (fun d : ℝ => (d,x)) (𝓝[>] 1) (𝓝[openWindow] (1,x)) := by
  have m : Tendsto (fun d : ℝ => (d-1)*x) (𝓝[>] 1) (𝓝 0) := by
    simpa using (show ContinuousAt (fun d : ℝ => (d-1)*x) 1 by fun_prop).continuousWithinAt
      (s := Ioi 1) |>.tendsto
  have l : Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1) := nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨l.prodMk_nhds tendsto_const_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin,m.eventually (gt_mem_nhds one_pos)]
    with d h j using ⟨h,p,j⟩

lemma inside_dense : interiorWindow ⊆ closure openWindow := by
  rintro ⟨d,x⟩ ⟨h,p,m⟩
  rcases (show 1 ≤ d from h).eq_or_lt with rfl|j
  · exact mem_closure_iff_nhdsWithin_neBot.mpr (vertical_inside p).neBot
  · exact subset_closure ⟨j,p,m⟩

variable {μ : ℝ≥0 → Measure ℂ} [∀ d, IsProbabilityMeasure (μ d)]
  (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d))
include hμ

lemma first_deriv {z : ℝ × ℝ} (h : z ∈ openWindow) :
    HasDerivAt (fun y => radialWindow μ (z.1,y)) (firstSlope μ z) z.2 := by
  have j := window_derivative hμ h.1 h.2.1 h.2.2
  exact j.congr_deriv (j.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ h.2.1.le)).symm

lemma slope_limit {x : ℝ} (p : 0 < x) :
    Tendsto (firstSlope μ) (𝓝[openWindow] (1,x)) (𝓝 (-(2*Critical.average p))) := by
  refine tendsto_iff_seq_tendsto.mpr fun z L => ?_
  obtain ⟨Z,I⟩ := tendsto_nhdsWithin_iff.mp L
  obtain ⟨N,w⟩ := eventually_atTop.mp I
  let v := fun n => z (n+N)
  have h (n) : v n ∈ openWindow := w _ (by omega)
  have V : Tendsto v atTop (𝓝 (1,x)) := Z.comp (tendsto_add_atTop_nat N)
  let d := fun n => (v n).1.toNNReal
  have hd (n) : 1 < (v n).1 := (h n).1
  have e (n) : (d n:ℝ) = (v n).1 := Real.coe_toNNReal _ (zero_lt_one.trans (hd n)).le
  let q : ℕ → Price := fun n => ⟨1-((v n).1-1)*(v n).2,sub_pos.mpr (h n).2.2,
    sub_lt_self _ (mul_pos (sub_pos.mpr (hd n)) (h n).2.1)⟩
  have a (n) : 1 < (d n:ℝ) := (hd n).trans_eq (e n).symm
  have m : Tendsto (fun n => (1-(q n:ℝ))/((d n:ℝ)-1)) atTop (𝓝 x) := by
    refine V.snd_nhds.congr fun n => ?_
    rw [e]
    simp [q,(sub_pos.mpr (hd n)).ne']
  let P : Critical x := ⟨d,q,a,V.fst_nhds.congr (fun n => (e n).symm),p,m⟩
  have t := P.slope_limit (fun n => MatrixEdge.radial (d n) (μ (d n)))
    (fun n => matches_radial (a n) (hμ _ (a n)))
  rw [← tendsto_add_atTop_iff_nat N]
  refine t.congr fun n => ?_
  change deriv (MatrixEdge.radial (d n) (μ (d n))) (q n) / ((d n:ℝ)-1) = firstSlope μ (v n)
  rw [e]
  exact (window_derivative hμ (hd n) (h n).2.1 (h n).2.2).unique (first_deriv hμ (h n))

lemma first_cont : ContinuousOn (firstSlope μ) openWindow :=
  fun _ h => (joint_window_derivative hμ h.1 h.2.1 h.2.2).continuousWithinAt

lemma extended_cont : ContinuousOn (extendedSlope μ) interiorWindow := by
  refine continuousOn_extendFrom inside_dense ?_
  rintro ⟨d,x⟩ ⟨h,p,m⟩
  rcases (show 1 ≤ d from h).eq_or_lt with rfl|j
  · exact ⟨_,slope_limit hμ p⟩
  exact ⟨_,first_cont hμ _ ⟨j,p,m⟩⟩

lemma extended_inside {z : ℝ × ℝ} (h : z ∈ openWindow) :
    extendedSlope μ z = firstSlope μ z := extendFrom_extends (first_cont hμ) _ h

lemma extended_at_one {x : ℝ} (p : 0 < x) :
    extendedSlope μ (1,x) = -(2*Critical.average p) :=
  extendFrom_eq (inside_dense ⟨le_rfl,p,by simp⟩) (slope_limit hμ p)

end SparseLaw.Slightly
