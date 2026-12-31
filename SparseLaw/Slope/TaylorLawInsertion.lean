module

public import SparseLaw.Slope.TaylorLawAverage
public import SparseLaw.Slope.PoissonReadZero
public import SparseLaw.Slope.PoissonDerivative

@[expose] public section


/-! # Identifying one signed Poisson insertion on arbitrary endpoints

The segment derivative initially gives only a contrast starting at
the current input. Subtraction of two such derivatives gives the
contrast on any pair of probability inputs with finite log moment. -/
open MeasureTheory Set Real Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
open Weak Survival PoissonLaw

lemma live_blend (P Q : LogProb) (t : UnitSeg) :
    (P.blend Q t).live = blend P.live Q.live t := by
  have e : (P.blend Q t).live.law = (blend P.live Q.live t).law := by
    change (P.blend Q t).law.map exp = _
    rw [P.blend_law Q t.2,Measure.map_add _ _ measurable_exp,
      Measure.map_smul _ measurable_exp.aemeasurable,Measure.map_smul _ measurable_exp.aemeasurable]
    rfl
  exact (show ∀ a b : RealLaw, a.law = b.law → a = b from by rintro ⟨a,_⟩ ⟨b,_⟩ h; cases h; rfl) _ _ e

lemma centre_live (P : LogProb) (n : ℕ) :
    Segment.centredLaw n P.live = Nodes.markLaw n P := by
  change Weak.centre n ((P.law.map exp).map log) = _
  rw [Measure.map_map measurable_log measurable_exp,show log ∘ exp = id by ext; simp,
    Measure.map_id]
  rfl

namespace Nodes
variable {d : ℝ≥0} (hd : 1 < (d:ℝ)) (q : Price)

def segmentAt (P Q : LogProb) : SegmentInput :=
  ⟨d,hd,q,P.live,Q.live,P.active,Q.active,volume,inferInstance⟩

lemma segment_blend (P Q : LogProb) (t : UnitSeg) :
    (segmentAt hd q P Q).lists.atLaw (P.blend Q t) =
      ((segmentAt hd q P Q).part t).later := by
  let S := segmentAt hd q P Q
  have e : (P.blend Q t).live = blend S.a S.b t := live_blend P Q t
  simp only [Lists.atLaw,SegmentInput.later,SegmentInput.part,e,S,segmentAt,SegmentInput.lists]

variable {hd q} {I : Set ℝ} {x C : ℝ} {n : ℕ} {f : UnitTest n}

lemma insertion_at (P Q : LogProb) (p : x ∈ I) (e : Inward.price (d-1) x = q)
    (h : Mixed ((segmentAt hd q P Q).lists.J f.k.val) (n+2) I C) :
    (segmentAt hd q P Q).lists.J f.k.val 0 x P [P.pair Q] =
      eval f (((segmentAt hd q P Q).lists.data.transport n).adjoint ((P.pair Q).delta n)) := by
  let S := segmentAt hd q P Q
  have t := (eval f).hasFDerivAt.comp_hasDerivWithinAt (0:ℝ) (S.derivative P.logs Q.logs n)
  have g : HasDerivWithinAt (fun u => S.lists.J f.k.val 0 x (P.blend Q u) [])
      (eval f (S.D n)) (Icc 0 1) 0 := by
    have v (u : ℝ) (b : u ∈ Icc (0:ℝ) 1) :
        S.lists.J f.k.val 0 x (P.blend Q u) [] = eval f (S.updateAlong n u) := by
      rw [S.lists.J_zero _ _ _ e,SegmentInput.updateAlong,dite_eq_left b]
      rw [show S.lists.atLaw (P.blend Q u) = (S.part ⟨u,b⟩).later from segment_blend hd q P Q ⟨u,b⟩]
      exact (Segment.read_law f ((S.part ⟨u,b⟩).later.update_log
        (show Integrable log (blend P.live Q.live ⟨u,b⟩).law by
          rw [← live_blend]; exact LogProb.logs _))).symm
    exact t.congr v (v 0 (left_mem_Icc.mpr zero_le_one))
  have j := h.insert 0 x p P Q [] (by simp) 0 (left_mem_Icc.mpr zero_le_one)
  have l := uniqueDiffOn_Icc (zero_lt_one : (0:ℝ) < 1) 0 (left_mem_Icc.mpr zero_le_one)
  have b := (j.derivWithin l).symm.trans (g.derivWithin l)
  rw [blend_zero] at b
  have z : S.D n = (S.lists.data.transport n).adjoint ((P.pair Q).delta n) := by
    change (S.lists.data.transport n).adjoint (Segment.centredLaw n Q.live -
      Segment.centredLaw n P.live) = _
    rw [centre_live,centre_live]
    rfl
  rw [z] at b
  exact b

lemma insertion_pair (P U V : LogProb) (p : x ∈ I) (e : Inward.price (d-1) x = q)
    (h : Mixed ((segmentAt hd q P V).lists.J f.k.val) (n+2) I C) :
    (segmentAt hd q P V).lists.J f.k.val 0 x P [U.pair V] =
      eval f (((segmentAt hd q P V).lists.data.transport n).adjoint ((U.pair V).delta n)) := by
  let S := segmentAt hd q P V
  obtain ⟨g,_,w⟩ := h.affine 0 x p P [] (by simp)
  have b (Y : LogProb) : g Y - g P =
      eval f ((S.lists.data.transport n).adjoint ((P.pair Y).delta n)) :=
    (w P Y).symm.trans (insertion_at (hd := hd) (q := q) (f := f) P Y p e h)
  rw [w,show g V - g U = (g V-g P)-(g U-g P) by ring,b,b,← map_sub,← map_sub]
  simp only [LogPair.delta,LogProb.pair,sub_sub_sub_cancel_right]
  rfl

lemma atPoint_blend (hd : 1 < (d:ℝ)) (q : Price) (P Q : LogProb) (t : UnitSeg) :
    (segmentAt hd q P Q).lists.atPoint (segmentAt hd q P Q).hb t =
      (segmentAt hd q (P.blend Q t) Q).lists := by
  have e := segment_blend hd q P Q t
  exact e.symm

theorem poisson_average (P Q : LogProb) (p : x ∈ I) (e : Inward.price (d-1) x = q)
    (h : Mixed ((segmentAt hd q P Q).lists.J f.k.val) (n+2) I C) :
    Average ((segmentAt hd q P Q).lists.J f.k.val) f ((segmentAt hd q P Q).action n).adjoint
      x P Q := by
  let S := segmentAt hd q P Q
  have b (U V : LogProb) :
      Integrable (fun t : UnitSeg => S.lists.J f.k.val 0 x (P.blend Q t) [U.pair V]) volume ∧
      eval f ((S.action n).adjoint ((U.pair V).delta n)) =
        ∫ t : UnitSeg, S.lists.J f.k.val 0 x (P.blend Q t) [U.pair V] := by
    have a : (fun t : UnitSeg => S.lists.J f.k.val 0 x (P.blend Q t) [U.pair V]) =
        S.lists.sampled S.hb f ((U.pair V).delta n) := by
      funext t
      rw [Lists.sampled,show S.lists.atPoint S.hb t =
        (segmentAt hd q (P.blend Q t) Q).lists from atPoint_blend hd q P Q t]
      exact insertion_pair (hd := hd) (q := q) (f := f) (P.blend Q t) U V p e h
    rw [a]
    exact S.lists.average_adjoint S.hb volume f _
  constructor
  · intro U V
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact (unitInterval.measurePreserving_coe.integrable_comp_emb
      unitInterval.measurableEmbedding_coe).mp (b U V).1
  intro U V
  have v := unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe
    (fun t => S.lists.J f.k.val 0 x (P.blend Q t) [U.pair V])
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one] at v
  exact (b U V).2.trans v

end Nodes
end SparseLaw.Slope.LogInsert
