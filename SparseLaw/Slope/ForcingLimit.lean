module

public import SparseLaw.Slope.RadialTest
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Weak continuity of the radial forcing in the value norm -/
open MeasureTheory Filter Topology Set Real
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert
open PoissonLaw Survival Stationary
namespace Probe
variable {b : Base} {P T : Probe b} {e t : ℝ} {z y : ℝ × ℝ}

lemma Similar.load (h : Similar P T e z y) (ht : 0 < t) :
    |P.load t z-T.load t y| ≤ 12*(b.d:ℝ)*e := by
  have C := h.cross
  have V := h.same.add (Rel.refl h.pos (div_pos ht b.dp).le)
  have i := h.price
  have j := h.same
  have k := i.mono (show e ≤ e+e by linarith [h.pos]) |>.add
    (((Rel.refl (le_refl (0:ℝ)) zero_le_one).mul C).mul V |>.mono (by simp))
  have a := b.dp
  have p := P.hq
  have q := T.hq
  have s := j.x0
  have r := j.y0
  have s' := C.x0
  have r' := C.y0
  have D : Rel (3*e) (P.diag t z) (T.diag t y) := by
    unfold diag Q LogInsert.V
    exact (i.div k (by positivity) (by positivity)).mono (by linarith)
  have f := (h.entries ht).2.2.2.mul D
  have m {P : Probe b} {z : ℝ × ℝ} (u : 0 ≤ z.1 ∧ 0 ≤ z.2) :
      P.r t z * P.diag t z ≤ 1 := by
    obtain ⟨l,g,J⟩ := P.weight ht u
    exact (mul_le_of_le_one_right g (P.diag_range ht u).2).trans (by linarith)
  have l := f.diff (by linarith [h.pos]) (m ⟨s,s'⟩) (m ⟨r,r'⟩)
  simp only [Probe.load,d,← mul_sub,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*(b.d:ℝ))]
  exact (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 2*(b.d:ℝ))).trans_eq (by ring)

end Probe
namespace Base
open Probe
variable (b : Base) {a c : RealLaw} {p e : ℝ}

def Tracks (P : Probe b) (δ : ℝ) := b.Near P δ ∧ ∀ u, |P.G u-b.probe.G u| ≤ δ

lemma tracks_insert (ha : ∀ᵐ x ∂a.law, 0 ≤ x) (hp : 0 < p)
    (A : Close a.law b.a.law e) (h : 0 ≤ e) (l : Rel e p b.q) :
    b.Tracks (b.insertLaw _ ha _ hp) (b.cost*e) := by
  refine ⟨b.perturbed ha hp A h l,fun u => ?_⟩
  have d := b.hd
  have k : 12*(b.d:ℝ) ≤ 40*(b.d:ℝ)^2 := by nlinarith
  refine b.compare ha hp A h l (K := 40*(b.d:ℝ)^2) (by positivity)
    (fun P => P.load (exp u)) (fun P => P.mload _) ?_ ?_
  · intro P z i j
    exact (P.load_bound (exp_pos u) ⟨i,j⟩).trans (by unfold Probe.d; linarith)
  · intro P Q δ z y H
    exact (H.load (exp_pos _)).trans (mul_le_mul_of_nonneg_right k H.pos)

lemma tracks_avg (ha : ∀ᵐ x ∂a.law, 0 ≤ x) (hc : ∀ᵐ x ∂c.law, 0 ≤ x)
    (hp : 0 < p) (A : Close a.law b.a.law e) (C : Close c.law b.a.law e)
    (h : 0 ≤ e) (l : Rel e p b.q) (ρ : Measure UnitSeg) [IsProbabilityMeasure ρ] :
    b.Tracks (b.avg ha hc p hp ρ) (b.cost*e) := by
  have t u := b.tracks_insert (blend_nn ha hc u) hp (Close.segment ha hc A C u) h l
  refine ⟨b.avg_near ha hc p hp ρ (fun u => (t u).1),fun x => ?_⟩
  exact b.avg_bound ha hc p hp ρ ((b.avg ha hc p hp ρ).load_int (exp_pos x))
    (fun u => (t u).2 x)

end Base
end SparseLaw.Slope.LogInsert
namespace SparseLaw.Slope.Survival
open LogInsert
variable {d : ℝ≥0} (hd : 1 < (d:ℝ)) (x : Price)

def between (w : Price × Price) : Probe (base hd x) :=
  Segment.atSegment (base hd x) w.2.2.1 (spec hd w.1).1.1 (spec hd w.2).1.1

lemma nearby_marks {e : ℝ} (h : 0 < e) :
    ∀ᶠ y in 𝓝 x, Close (law hd y).law (law hd x).law e := by
  have H := live_spec hd x
  let hs : 1-chi d ∈ Ioc (0:ℝ) 1 := ⟨H.pos,H.le⟩
  filter_upwards [((log_cont hd).tendsto x).eventually (weak_close hs _ h)] with y j
  rwa [full_eq hs (live_spec hd y),full_eq hs H] at j

theorem tracks {δ : ℝ} (l : 0 < δ) :
    ∀ᶠ w in 𝓝 (x,x), (base hd x).Tracks (between hd x w) δ := by
  let b := base hd x
  have k : 0 < b.cost := by unfold Base.cost; have := b.dp; positivity
  let e := δ/b.cost
  have h : 0 < e := div_pos l k
  have j := nearby_marks hd x h
  have t : Tendsto (fun w : Price × Price => (w.2:ℝ)) (𝓝 (x,x)) (𝓝 b.q) :=
    (continuous_subtype_val.comp continuous_snd).tendsto _
  filter_upwards [(continuous_fst.tendsto (x,x)).eventually j,
    (continuous_snd.tendsto (x,x)).eventually j,t.eventually (b.price_near h)] with w A C H
  have V := b.tracks_avg (spec hd w.1).1.1.nonneg (spec hd w.2).1.1.nonneg
    w.2.2.1 A C h.le H.2 (volume : Measure UnitSeg)
  rwa [show b.cost*e = δ from mul_div_cancel₀ _ k.ne'] at V

end SparseLaw.Slope.Survival
