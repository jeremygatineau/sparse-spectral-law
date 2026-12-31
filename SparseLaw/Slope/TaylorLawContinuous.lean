module

public import SparseLaw.Slope.TaylorLawJoint

@[expose] public section


/-! # Continuity of the actual inward derivatives through degree one -/
open MeasureTheory Set Real Filter Topology Metric
noncomputable section
namespace SparseLaw.Slope.LogInsert.Nodes
open Survival
variable {I : Set ℝ} {f : ℝ → ℝ} {C : ℝ} {k : ℕ} {F : ℝ × ℝ → ℝ}

lemma from_rect (h : RectSlopes C k I univ (fun x _ => f x)) : Bounded C k I f := by
  intro xs x l v
  induction xs generalizing k I f with
  | nil => exact h.bound _ v 0 (mem_univ _)
  | cons a xs ih =>
    cases k with
    | zero => simp at l
    | succ k => exact ih (f := slope f a) (h.2.1 a v.1) (by simpa using l) v.2

def prime (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := deriv (fun y => F (z.1,y)) z.2

lemma node_deriv (h : Bounded C (k+2) I f) (p : 0 ≤ C) (a : IsOpen I)
    {x : ℝ} (v : x ∈ I) : HasDerivAt f (deriv f x) x :=
  (((h.rect p).partial_x a.uniqueDiffOn v (mem_univ 0)).hasDerivAt
    (a.mem_nhds v)).differentiableAt.hasDerivAt

lemma UniformNodes.prime (h : UniformNodes F) : UniformNodes (Nodes.prime F) := by
  intro w k
  obtain ⟨δ,C,d,p,b⟩ := h w (k+2)
  refine ⟨δ,((k+1:ℕ)+1:ℝ)*C,d,by positivity,fun t a l => ?_⟩
  have r := b t a l
  exact from_rect ((r.rect p).deriv (g := fun x _ => Nodes.prime F (t,x)) p
    isOpen_ball.uniqueDiffOn (fun x v _ _ => (node_deriv r p isOpen_ball v).hasDerivWithinAt)).pred

lemma secant_error (h : Bounded C 2 I f) (p : 0 ≤ C) (a : IsOpen I)
    {x y : ℝ} (v : x ∈ I) (u : y ∈ I) (j : y ≠ x) :
    dist (slope f x y) (deriv f x) ≤ C * dist y x := by
  have t := (node_deriv (k := 0) h p a v).tendsto_slope
  have l : Tendsto id (𝓝[≠] x) (𝓝 x) := nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.dist t)
    ((tendsto_const_nhds.dist l).const_mul C)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (a.mem_nhds v)] with z b c
  have e := (((h.rect p).2.1 x v).lip (mem_univ 0)).dist_le_mul y ⟨u,j⟩ z ⟨c,b⟩
  rwa [Real.coe_toNNReal _ p] at e

lemma shifted_cont {w : ℝ × ℝ} (v : w ∈ interiorWindow)
    (c : ContinuousOn F interiorWindow) {h : ℝ} (j : (w.1,w.2+h) ∈ interiorWindow) :
    ContinuousWithinAt (fun z : ℝ × ℝ => slope (fun y => F (z.1,y)) z.2 (z.2+h))
      interiorWindow w := by
  let m := fun z : ℝ × ℝ => (z.1,z.2+h)
  have e : Tendsto m (𝓝[interiorWindow] w) (𝓝[interiorWindow] (m w)) := by
    have d := (show Continuous m by unfold m; fun_prop).continuousWithinAt (x := w)
      (s := interiorWindow)
    refine tendsto_nhdsWithin_iff.mpr ⟨d,?_⟩
    have z : Tendsto (fun u => ((m u).1-1)*(m u).2)
        (𝓝[interiorWindow] w) (𝓝 (((m w).1-1)*(m w).2)) :=
      (d.tendsto.fst_nhds.sub_const _).mul d.tendsto.snd_nhds
    filter_upwards [self_mem_nhdsWithin,d.tendsto.snd_nhds.eventually
      (lt_mem_nhds (show 0 < (m w).2 from j.2.1)),z.eventually (gt_mem_nhds j.2.2)] with y b p q
    exact ⟨b.1,p,q⟩
  simp only [slope_def_field,add_sub_cancel_left,div_eq_mul_inv]
  exact (((c _ j).tendsto.comp e).sub (c w v).tendsto).mul_const h⁻¹

theorem UniformNodes.cont_prime (h : UniformNodes F) (c : ContinuousOn F interiorWindow) :
    ContinuousOn (Nodes.prime F) interiorWindow := by
  intro w v
  obtain ⟨δ,C,p,b,q⟩ := h ⟨w,v⟩ 2
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have l : Tendsto (fun r : ℝ => C*|r|) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).abs.const_mul C)
  have a : Tendsto (fun r : ℝ => (w.1-1)*(w.2+r)) (𝓝[>] 0) (𝓝 ((w.1-1)*w.2)) := by
    simpa using (((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_add w.2).const_mul (w.1-1))
  have t : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have m := show 0 < ε/3 by positivity
  obtain ⟨r,o,g,j,f⟩ := (Filter.Eventually.and (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin)
    ((l.eventually (gt_mem_nhds m)).and ((a.eventually (gt_mem_nhds v.2.2)).and
      (t.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < δ by simpa)))))).exists
  have r₀ : 0 < r := o
  have y : (w.1,w.2+r) ∈ interiorWindow := ⟨v.1,add_pos v.2.1 r₀,j⟩
  let S := fun z : ℝ × ℝ => slope (fun u => F (z.1,u)) z.2 (z.2+r)
  have i : ContinuousWithinAt S interiorWindow w := shifted_cont v c y
  have z : ∀ᶠ x in 𝓝[interiorWindow] w, dist (S x) (Nodes.prime F x) < ε/3 := by
    have L : Tendsto id (𝓝[interiorWindow] w) (𝓝 w) := nhdsWithin_le_nhds
    have E : w.2+r ∈ ball w.2 δ := by rw [mem_ball,Real.dist_eq,add_sub_cancel_left]; exact f
    filter_upwards [self_mem_nhdsWithin,L.fst_nhds.eventually (ball_mem_nhds w.1 p),
      L.snd_nhds.eventually (ball_mem_nhds w.2 p),
      (L.snd_nhds.add_const r).eventually (isOpen_ball.mem_nhds E)] with x h₁ h₂ h₃ h₄
    have B := q x.1 h₁.1 (by simpa only [mem_ball,Real.dist_eq,id_eq] using h₂)
    refine (secant_error B b isOpen_ball h₃ h₄ (ne_of_gt (lt_add_of_pos_right _ r₀))).trans_lt ?_
    change C * dist (x.2+r) x.2 < ε/3
    rw [Real.dist_eq,add_sub_cancel_left]
    exact g
  have Z := z.self_of_nhdsWithin v
  filter_upwards [z,Metric.tendsto_nhds.mp i.tendsto _ m] with x r s
  exact (dist_triangle4 _ (S x) (S w) _).trans_lt (by rw [dist_comm _ (S x)]; linarith)

end SparseLaw.Slope.LogInsert.Nodes
