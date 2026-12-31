module

public import SparseLaw.Slope.PriceSupport

@[expose] public section


/-! # The shortened stationary comparison at fixed degree

Place the two selected input laws at the endpoints of the segment,
always using the new price in the operator and the geometric lift.
The absolute log price change is divided by 1−r after cancellation
of the common active mass s.
-/
open MeasureTheory Set Real Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival
open Stationary Stationary.Tree LogInsert LogInsert.Segment PoissonLaw

variable {d : ℝ≥0} (hd : 1 < (d:ℝ)) (q p : Price)

def path : SegmentInput :=
  ⟨d,hd,p,liveLaw hd q,liveLaw hd p,(live_spec hd q).active,(live_spec hd p).active,
    (volume : Measure UnitSeg),inferInstance⟩

theorem stationary_identity {f y : C1}
    (e : (path hd q p).operator.system 1 f = y) :
    let L := (path hd q p).lists
    (1-chi d)*((1-L.r)*(live (liveLaw hd p) (anti y.val) -
      live (liveLaw hd q) (anti y.val))) =
      price d (law hd q) q p (anti (L.expand f).val) := by
  let L := (path hd q p).lists
  have a := (spec hd q).1.1
  have c := (spec hd p).1.1
  have z := (path hd q p).conjugate a.nonneg c.nonneg (live_spec hd q) (live_spec hd p) f
  rw [e] at z
  have j := solve_test (b := base hd p) p.2.1 q.2.1 a c (live_spec hd q) (live_spec hd p)
    (k := L.expand f) (f := (1-L.r) • y) z
  rw [linear_live,linear_live,← mul_sub] at j
  exact j

theorem stationary_bound {C : ℕ → ℝ} (b : ∀ n, 0 < C n)
    (h : (path hd q p).operator.Higher C) (n : ℕ) :
    ‖centredLaw n (liveLaw hd p)-centredLaw n (liveLaw hd q)‖ ≤
      C n*(|log (p:ℝ)-log q|/(1-(path hd q p).lists.r)) := by
  let S := path hd q p
  let L := S.lists
  have sp := (live_spec hd q).pos
  have r := sub_pos.mpr L.lt
  have u := b n
  apply Weak.norm_le (mul_nonneg u.le (div_nonneg (abs_nonneg _) r.le))
  intro y
  obtain ⟨⟨f,e,_⟩,w⟩ := h n 1 le_rfl 1 ⟨zero_le_one,le_rfl⟩ _ _ y.unit
  have v := w f e
  rw [mul_one] at v
  have m : S.operator.system 1 f = y.k := by
    apply C1.ext
    intro t
    rw [Branch.system_val,← S.operator.T_one f.val]
    exact e t
  have j := active_price (b := base hd p) p.2.1 q.2.1 (spec hd q).1.1 (live_spec hd q)
    (L.expand f).val
  have t : ‖(L.expand f).val‖ ≤ C n :=
    (L.expand_bound f).trans (f.val_le.trans v.test_bound)
  have l := stationary_identity hd q p m
  change (1-chi d)*((1-L.r)*_) = price (base hd p).d (law hd q) q p (anti (L.expand f).val) at l
  rw [← l,abs_mul,abs_of_pos sp,abs_mul,abs_of_pos r,mul_le_mul_iff_right₀ sp] at j
  rw [map_sub,read_law y ((base hd p).live_log_int (live_spec hd p)),
    read_law y ((base hd q).live_log_int (live_spec hd q)),Real.norm_eq_abs,
    ← mul_div_assoc,le_div_iff₀ r,mul_comm _ (1-L.r)]
  exact j.trans (mul_le_mul_of_nonneg_right t (abs_nonneg _))

end SparseLaw.Slope.Survival
