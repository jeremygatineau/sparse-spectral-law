module

public import SparseLaw.Slope.TaylorLawSides

@[expose] public section


/-! # Glue the interior estimates to the one-sided boundary estimates -/
open MeasureTheory Set Filter Topology Metric
noncomputable section
namespace SparseLaw.Slope.LogInsert.Nodes
open Survival RadialTaylor
variable {F : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {r : ℕ}

def error (F : ℝ × ℝ → ℝ) (r : ℕ) (z : ℝ × ℝ) (h : ℝ) :=
  |F (move z h) - ∑ i ∈ Finset.range (r+1), coefficients F z i * h^i|

def LocalBound (F : ℝ × ℝ → ℝ) (r : ℕ) (z : ℝ × ℝ) :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ y ∈ window, dist y z < δ →
    ∀ h : ℝ, |h| < δ → move y h ∈ window → error F r y h ≤ C * |h|^(r+1)

lemma estimate {I : Set ℝ} {C : ℝ} {v : ℝ}
    (h : Bounded C (r+1) I (fun x => F (z.1,x))) (p : 0 ≤ C)
    (a : UniqueDiffOn ℝ I) (s : I ⊆ Ici 0) (o : ∀ y ∈ I, I ∈ 𝓝[Ici 0] y)
    (c : Convex ℝ I) (u : z.2 ∈ I) (b : z.2+v ∈ I) :
    error F r z v ≤ derivativeCost r*C * |v|^(r+1) := by
  have e : (∑ i ∈ Finset.range (r+1), coefficients F z i * v^i) =
      sidePoly r (fun x => F (z.1,x)) z.2 v := by
    apply Finset.sum_congr rfl
    intro i _
    unfold coefficients
    ring
  rw [error,e]
  exact side_remainder (h.rect p) p a s o z.2 v (segment c u b)

lemma UniformNodes.local_bound (h : UniformNodes F) (v : z ∈ interiorWindow) (r : ℕ) :
    LocalBound F r z := by
  obtain ⟨δ,C,b,p,q⟩ := h ⟨z,v⟩ (r+1)
  let η := min δ z.2
  have a : 0 < η := lt_min b v.2.1
  have i : η ≤ δ := min_le_left _ _
  have j : ball z.2 η ⊆ Ici 0 := by
    intro y u
    rw [mem_ball,Real.dist_eq] at u
    change 0 ≤ y
    linarith [(abs_lt.mp u).1,show η ≤ z.2 from min_le_right _ _]
  refine ⟨η/2,derivativeCost r*C,half_pos a,mul_nonneg (derivativeCost_pos _).le p,
    fun y l m t g _ => ?_⟩
  rw [Prod.dist_eq,max_lt_iff] at m
  have w := q y.1 l.1 (by rw [← Real.dist_eq]; exact m.1.trans_le (by linarith))
  have h' : Bounded C (r+1) (ball z.2 η) (fun x => F (y.1,x)) :=
    fun xs x e f => w xs x e (f.mono (ball_subset_ball i))
  refine estimate h' p isOpen_ball.uniqueDiffOn j
    (fun _ e => mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds e)) (convex_ball _ _)
    (m.2.trans (half_lt_self a)) ?_
  rw [mem_ball]
  exact (dist_triangle _ y.2 _).trans_lt (by
    rw [Real.dist_eq,add_sub_cancel_left]
    linarith [m.2])

lemma EdgeBounds.local_bound (h : EdgeBounds F) (v : z ∈ window) (w : z.2 = 0) (r : ℕ) :
    LocalBound F r z := by
  obtain ⟨η,b,C,p,q⟩ := h (z.1+1) (by linarith [v.1]) (r+1)
  refine ⟨min (η/2) 1,derivativeCost r*C,by positivity,mul_nonneg (derivativeCost_pos _).le p,
    fun y l m t g e => ?_⟩
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,w,sub_zero] at m
  have d : y.1 ∈ Icc 1 (z.1+1) := ⟨l.1,by linarith [(abs_lt.mp (lt_min_iff.mp m.1).2).2]⟩
  have o (u : ℝ) (a : u ∈ Ico 0 η) : Ico 0 η ∈ 𝓝[Ici 0] u :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds a.2))
  have A := of_bddSlopes (q y.1 d) (show Ico 0 η ⊆ Icc 0 η from Ico_subset_Icc_self)
  have s := (abs_lt.mp (lt_min_iff.mp m.2).1).2
  exact estimate A p (uniqueDiffOn_Ico _ _) Ico_subset_Ici_self o (convex_Ico _ _)
    ⟨l.2.1,by linarith⟩ ⟨e.2.1,by linarith [(abs_lt.mp (lt_min_iff.mp g).1).2]⟩

theorem series (c : ContinuousOn F window) (u : UniformNodes F) (b : EdgeBounds F) :
    Expansions F (coefficients F) := by
  refine ⟨c,fun z _ => by simp [coefficients],fun z v r => ?_⟩
  have h : LocalBound F r z := by
    rcases v.2.1.eq_or_lt with e|e
    · exact b.local_bound v e.symm r
    exact u.local_bound ⟨v.1,e,v.2.2⟩ r
  obtain ⟨δ,C,p,d,e⟩ := h
  refine ⟨C,d,?_⟩
  have l := (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z p)) :
    window ∩ ball z δ ∈ 𝓝[window] z)
  filter_upwards [Filter.prod_mem_prod l (ball_mem_nhds (0:ℝ) p)] with y m a
  exact e y.1 m.1.1 m.1.2 y.2 (by simpa [mem_ball,Real.dist_eq] using m.2) a

end SparseLaw.Slope.LogInsert.Nodes
