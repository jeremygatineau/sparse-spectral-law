module

public import SparseLaw.Slope.StationarySegment

@[expose] public section


/-! # Price and degree in a two-law comparison

Each comparison is at a common degree. The prefactor from dividing
the absolute log price change by 1−r tends to one third in the
inward coordinate, uniformly as both prices move.
-/
open MeasureTheory Set Real Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival
open Stationary Stationary.Tree LogInsert LogInsert.Segment PoissonLaw

structure PricePair where
  d : ℝ≥0
  hd : 1 < (d:ℝ)
  q : Price
  p : Price

namespace PricePair
variable (B : PricePair)

def coord (t : Price) := (1-(t:ℝ))/((B.d:ℝ)-1)
def location := ((B.d:ℝ),B.coord B.q,B.coord B.p)
def segment := path B.hd B.q B.p
def factor := 1/(min (B.p:ℝ) B.q*((1-B.segment.lists.r)/((B.d:ℝ)-1)))

lemma log_ineq (p q : Price) : |log (p:ℝ)-log q| ≤ |(p:ℝ)-q|/min (p:ℝ) q := by
  have up (x y : Price) : log (x:ℝ)-log y ≤ |(x:ℝ)-y|/min (x:ℝ) y := by
    have i := x.2.1
    have j := y.2.1
    have e := log_le_sub_one_of_pos (div_pos i j)
    rw [Real.log_div i.ne' j.ne',show (x:ℝ)/y-1 = ((x:ℝ)-y)/y by
      rw [sub_div,div_self j.ne']] at e
    exact e.trans ((div_le_div_of_nonneg_right (le_abs_self _) j.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) (lt_min i j) (min_le_right _ _)))
  refine abs_sub_le_iff.mpr ⟨up p q,?_⟩
  rw [abs_sub_comm,min_comm]
  exact up q p

theorem price_bound :
    |log (B.p:ℝ)-log B.q|/(1-B.segment.lists.r) ≤
      B.factor * |B.coord B.p-B.coord B.q| := by
  have s := sub_pos.mpr B.hd
  have m := lt_min B.p.2.1 B.q.2.1
  have r := sub_pos.mpr B.segment.lists.lt
  refine (div_le_div_of_nonneg_right (log_ineq B.p B.q) r.le).trans_eq ?_
  rw [coord,coord,← sub_div,sub_sub_sub_cancel_left,abs_div,abs_of_pos s,abs_sub_comm
    (B.q:ℝ),factor]
  field_simp

variable {x : ℝ} {u : ℕ → PricePair}

lemma paths (p : 0 < x) (l : Tendsto (fun n => (u n).location) atTop (𝓝 (1,x,x))) :
    Tendsto (fun n => (u n).segment.point) atTop (𝓝 (SegmentInput.centre p)) ∧
    Tendsto (fun n => (u n).factor) atTop (𝓝 (1/3)) := by
  let Q : Critical x := ⟨fun n => (u n).d,fun n => (u n).q,fun n => (u n).hd,
    l.fst_nhds,p,l.snd_nhds.fst_nhds⟩
  let P : Critical x := ⟨fun n => (u n).d,fun n => (u n).p,fun n => (u n).hd,
    l.fst_nhds,p,l.snd_nhds.snd_nhds⟩
  refine ⟨(P.degree.prodMk_nhds P.price).prodMk_nhds (Q.live_logs.prodMk_nhds P.live_logs),?_⟩
  have t := (P.q_limit.min Q.q_limit).mul P.branch_gap
  rw [min_self,one_mul] at t
  exact tendsto_const_nhds.div t (by norm_num)

lemma approach (p : 0 < x) {F : SegmentInput.Space → Prop}
    (h : ∀ᶠ v in 𝓝 (SegmentInput.centre p), F v) {b : ℝ} (t : 1/3 < b) :
    ∀ᶠ w in 𝓝 ((1:ℝ),x,x), ∀ B : PricePair, B.location = w →
      F B.segment.point ∧ B.factor < b := by
  by_contra! bad
  have i (n : ℕ) : ∃ B : PricePair, dist B.location (1,x,x) < 1/((n:ℝ)+1) ∧
      ¬ (F B.segment.point ∧ B.factor < b) := by
    obtain ⟨w,⟨B,e,j⟩,m⟩ := (bad.and_eventually (Metric.ball_mem_nhds _
      (by positivity : 0 < 1/((n:ℝ)+1)))).exists
    refine ⟨B,e.symm ▸ m,?_⟩
    simpa using j
  choose u a j using i
  have l := tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun n => (a n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨q,r⟩ := paths p (u := u) l
  obtain ⟨n,v⟩ := ((q.eventually h).and (r.eventually (gt_mem_nhds t))).exists
  exact j n v

theorem neighbourhood (p : 0 < x) {b : ℝ} (t : 1/3 < b) :
    ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧
      ∀ᶠ w in 𝓝 ((1:ℝ),x,x), ∀ B : PricePair, B.location = w → ∀ n,
        ‖centredLaw n (liveLaw B.hd B.p)-centredLaw n (liveLaw B.hd B.q)‖ ≤
          C n*(|log (B.p:ℝ)-log B.q|/(1-B.segment.lists.r)) ∧
        C n*(|log (B.p:ℝ)-log B.q|/(1-B.segment.lists.r)) ≤
          C n*(b*|B.coord B.p-B.coord B.q|) := by
  obtain ⟨C,c,h⟩ := SegmentInput.higher p
  refine ⟨C,c,?_⟩
  filter_upwards [approach p h t] with w v B e n
  obtain ⟨j,r⟩ := v B e
  exact ⟨stationary_bound B.hd B.q B.p c (j B.segment rfl) n,
    mul_le_mul_of_nonneg_left (B.price_bound.trans
      (mul_le_mul_of_nonneg_right r.le (abs_nonneg _))) (c n).le⟩

end PricePair
end SparseLaw.Slope.Survival
