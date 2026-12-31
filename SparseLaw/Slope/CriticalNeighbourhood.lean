module

public import SparseLaw.Slope.CriticalSegment

@[expose] public section


/-! # One neighbourhood for arbitrary segment averages -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw LogInsert

structure SegmentInput where
  d : ℝ≥0
  hd : 1 < (d:ℝ)
  p : Price
  a : RealLaw
  b : RealLaw
  ha : ∀ᵐ x ∂a.law, 0 < x
  hb : ∀ᵐ x ∂b.law, 0 < x
  ρ : Measure UnitSeg
  prob : IsProbabilityMeasure ρ

attribute [instance] SegmentInput.prob

namespace SegmentInput
open Stationary Stationary.Tree Slightly

abbrev Space := (ℝ × ℝ) × ProbabilityMeasure ℝ × ProbabilityMeasure ℝ

def point (S : SegmentInput) : Space :=
  (((S.d:ℝ),(1-(S.p:ℝ))/((S.d:ℝ)-1)),logLaw S.a,logLaw S.b)

def centre {x : ℝ} (p : 0 < x) : Space :=
  ((1,x),logLaw (cubicLaw p),logLaw (cubicLaw p))

def lists (S : SegmentInput) : Lists :=
  let b := base S.hd S.p
  let h := live_spec S.hd S.p
  ⟨S.d,S.p,1-chi S.d,S.hd,S.p.2.1,h.pos,h.survival b.law b.dp b.hq,S.a,S.ha⟩

def operator (S : SegmentInput) := (S.lists.average S.hb S.ρ).branch

theorem segments {x : ℝ} (p : 0 < x) {S : ℕ → SegmentInput}
    (h : Tendsto (fun n => (S n).point) atTop (𝓝 (centre p))) :
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ((S n).lists.average (S n).hb (S n).ρ).Perturb
      (@Cubic.data (x-1) (fix (x-1)) (fix_fixed p).prob) ε := by
  let P : Critical x :=
    ⟨fun n => (S n).d,fun n => (S n).p,fun n => (S n).hd,h.fst_nhds.fst_nhds,p,h.fst_nhds.snd_nhds⟩
  exact P.segment_perturb (fun n => (S n).a) (fun n => (S n).b)
    (fun n => (S n).ha) (fun n => (S n).hb) h.snd_nhds.fst_nhds h.snd_nhds.snd_nhds (fun n => (S n).ρ)

theorem near_segments {x : ℝ} (p : 0 < x) {ε : ℝ} (a : 0 < ε) :
    ∀ᶠ z in 𝓝 (centre p), ∀ S : SegmentInput, S.point = z →
      (S.lists.average S.hb S.ρ).Perturb
        (@Cubic.data (x-1) (fix (x-1)) (fix_fixed p).prob) ε := by
  let _ := (fix_fixed p).prob
  let R := Cubic.data (x-1) (fix (x-1))
  let _ := TopologicalSpace.metrizableSpaceMetric Space
  by_contra! bad
  have H (n : ℕ) : ∃ S : SegmentInput, dist S.point (centre p) < 1/((n:ℝ)+1) ∧
      ¬ (S.lists.average S.hb S.ρ).Perturb R ε := by
    obtain ⟨z,⟨S,e,t⟩,m⟩ := (bad.and_eventually
      (Metric.ball_mem_nhds (centre p) (by positivity : 0 < 1/((n:ℝ)+1)))).exists
    exact ⟨S,e.symm ▸ m,t⟩
  choose S h j using H
  have l : Tendsto (fun n => (S n).point) atTop (𝓝 (centre p)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (h n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨n,k⟩ := (segments p l ε a).exists
  exact j n k

theorem along {x : ℝ} (p : 0 < x) {S : ℕ → SegmentInput}
    (h : Tendsto (fun n => (S n).point) atTop (𝓝 (centre p))) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, (S n).operator.Controlled C := by
  let _ := (fix_fixed p).prob
  obtain ⟨ε,t,C,k,l⟩ := Cubic.robust (fix_fixed p)
  exact ⟨C,k,(segments p h ε t).mono fun n j => l _ j⟩

theorem neighbourhood {x : ℝ} (p : 0 < x) :
    ∃ C > (0:ℝ), ∀ᶠ z in 𝓝 (centre p), ∀ S : SegmentInput,
      S.point = z → S.operator.Controlled C := by
  let _ := (fix_fixed p).prob
  obtain ⟨ε,t,C,k,l⟩ := Cubic.robust (fix_fixed p)
  refine ⟨C,k,?_⟩
  filter_upwards [near_segments p t] with z h S e using l _ (h S e)

end SegmentInput
end SparseLaw.Slope.Survival
