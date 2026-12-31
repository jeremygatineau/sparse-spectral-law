module

public import SparseLaw.Flow.Triangle
public import Mathlib.Topology.Order.Compact

@[expose] public section


/-! # Uniform comparison on the triangle

A diagonal discrepancy keeps the central diagonal away from both zero and
one. Bounded cost against a trial point therefore bounds every logarithm
from below at a point arbitrarily close to the midpoint. -/
open Set Filter Topology
noncomputable section
namespace SparseLaw.Flow
open Slightly

variable {a b c t C δ : ℝ} {x y z : Tri}

lemma Inside.sum (x : Tri) : x.1+x.2+rest x = 1 := by unfold rest; ring

private lemma log_weight (ha : 0 < a) : -1 ≤ a*Real.log a := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [Real.log_inv] at h
  nlinarith [mul_le_mul_of_nonneg_left h ha.le, mul_inv_cancel₀ ha.ne']

private lemma coord_cost (ha : 0 < a) (hc : 0 < c) (hc1 : c < 1)
    (hb : 0 < b) (hb1 : b ≤ 1-a) (hb2 : b ≤ 1-c) (hb3 : b ≤ c) :
    -2 + 2*Real.log b + b*(-Real.log a) ≤ gradCost a c := by
  have h1 : a < 1 := by linarith
  have h2 : Real.log b ≤ 0 := Real.log_nonpos hb.le (by linarith)
  have L {u : ℝ} (hu : 0 < u) (hu1 : u < 1) (h : b ≤ 1-u) :
      -1 + Real.log b ≤ u*Slightly.slope u := by
    rw [Slightly.slope, Real.log_mul hu.ne' (by linarith)]
    nlinarith [log_weight hu, Real.log_le_log hb h]
  have N {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
      Slightly.slope u ≤ Real.log u ∧ Real.log u ≤ 0 :=
    ⟨Real.log_le_log (mul_pos hu (by linarith)) (by nlinarith), Real.log_nonpos hu.le hu1.le⟩
  unfold gradCost
  nlinarith [L ha h1 hb1, L hc hc1 hb2, mul_le_mul_of_nonneg_left (N ha h1).1 hc.le,
    mul_nonpos_of_nonneg_of_nonpos ha.le ((N hc hc1).1.trans (N hc hc1).2),
    mul_le_mul_of_nonpos_right hb3 (N ha h1).2]

private lemma trial_lower (hx : Inside x) (hz : Inside z) (hb : 0 < b)
    (hx1 : b ≤ x.1) (hx2 : b ≤ 1-x.1)
    (hz1 : b ≤ z.1) (hz2 : b ≤ z.2) (hz3 : b ≤ rest z) (h : triCost x z ≤ C) :
    Real.exp ((-6+6*Real.log b-C)/b) ≤ x.2 ∧ Real.exp ((-6+6*Real.log b-C)/b) ≤ rest x := by
  obtain ⟨i,j,k⟩ := hx
  obtain ⟨l,m,n⟩ := hz
  have sx := Inside.sum x
  have sz := Inside.sum z
  have A := coord_cost i l (by linarith) hb hx2 (by linarith) hz1
  have B := coord_cost j m (by linarith) hb (by linarith) (by linarith) hz2
  have D := coord_cost k n (by linarith) hb (by linarith) (by linarith) hz3
  unfold triCost at h
  have P {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) := mul_nonpos_of_nonneg_of_nonpos hb.le
    (Real.log_nonpos hu.le hu1)
  rw [← Real.le_log_iff_exp_le j, ← Real.le_log_iff_exp_le k, div_le_iff₀ hb, div_le_iff₀ hb]
  constructor <;> linarith [P i (by linarith), P j (by linarith), P k (by linarith)]

private lemma middle_bound (hδ : 0 < δ) (hb : 0 < b) (hC : 0 < C) :
    ∃ ε > 0, ∀ x y z : Tri, Inside x → Inside y → Inside z →
      b ≤ z.1 → b ≤ z.2 → b ≤ rest z → triCost x z ≤ C → triCost y z ≤ C →
      δ ≤ x.1-y.1 → triCost x y ≤ ε →
      ε ≤ x.2+y.2 ∧ ε ≤ rest x+rest y := by
  let p := min b (δ/4)
  have hp : 0 < p := by unfold p; positivity
  let r := Real.exp ((-6+6*Real.log p-(1+C))/p)
  have hr : 0 < r := Real.exp_pos _
  let s := min (1/2) (r/2)
  have hs : 0 < s := by unfold s; positivity
  have hs1 : s ≤ 1/2 := min_le_left _ _
  have hs2 : s ≤ r/2 := min_le_right _ _
  refine ⟨s, hs, ?_⟩
  intro x y z hx hy hz h1 h2 h3 h4 h5 h6 h7
  have st : s < 1 := by linarith
  have M := mix_le hs st hx hy hz
  have hc : triCost (mixTri s x y z) z ≤ 1+C := by
    apply le_of_mul_le_mul_left _ hs
    have a : ((1-s)/2)^2 ≤ 1 := by nlinarith
    have d : 0 ≤ (1-s)/2 := by linarith
    nlinarith only [M, mul_le_mul a h7 (tri_nn hx hy) zero_le_one,
      mul_le_mul_of_nonneg_left (add_le_add h4 h5) (mul_nonneg hs.le d),
      mul_nonneg (sq_nonneg s) hC.le]
  have X := Inside.sum x
  have Y := Inside.sum y
  have Z := Inside.sum z
  have P : p ≤ δ/4 := min_le_right _ _
  have Q : p ≤ b := min_le_left _ _
  obtain ⟨i,j,k⟩ := hx
  obtain ⟨l,m,n⟩ := hy
  obtain ⟨u,v,w⟩ := hz
  have e : p ≤ (mixTri s x y z).1 ∧ p ≤ 1-(mixTri s x y z).1 := by
    simp only [mixTri, mixCoord]
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ 1/2-s by linarith) (add_pos i l).le]
    · nlinarith [mul_nonneg (show 0 ≤ 1/2-s by linarith) (show 0 ≤ 2-x.1-y.1 by linarith)]
  have L := trial_lower (mix_inside hs st ⟨i,j,k⟩ ⟨l,m,n⟩ ⟨u,v,w⟩)
    ⟨u,v,w⟩ hp e.1 e.2 (Q.trans h1) (Q.trans h2) (Q.trans h3) hc
  change r ≤ (mixTri s x y z).2 ∧ r ≤ rest (mixTri s x y z) at L
  rw [mix_rest] at L
  simp only [mixTri, mixCoord] at L
  constructor <;> nlinarith

private lemma tri_cont (hx : Inside x) (hy : Inside y) :
    ContinuousAt (fun p : Tri × Tri => triCost p.1 p.2) (x,y) := by
  have X := Inside.sum x
  have Y := Inside.sum y
  obtain ⟨a,b,c⟩ := hx
  obtain ⟨i,j,k⟩ := hy
  unfold triCost gradCost Slightly.slope rest
  unfold rest at X Y c k
  fun_prop (disch := dsimp; apply mul_ne_zero <;> linarith)

private lemma strict_uniform (hb : 0 < b) :
    ∃ ε > 0, ∀ x y : Tri, b ≤ x.1 → b ≤ x.2 → b ≤ rest x →
      b ≤ y.1 → b ≤ y.2 → b ≤ rest y → b ≤ x.1-y.1 → ε ≤ triCost x y := by
  let S : Set (Tri × Tri) := {p | b ≤ p.1.1 ∧ b ≤ p.1.2 ∧ b ≤ rest p.1 ∧
    b ≤ p.2.1 ∧ b ≤ p.2.2 ∧ b ≤ rest p.2 ∧ b ≤ p.1.1-p.2.1}
  have cl : IsClosed S := by
    simp only [S, rest, ofPred_and]
    repeat' first | apply IsClosed.inter | apply isClosed_le <;> fun_prop
  have cp : IsCompact S := by
    refine (isCompact_Icc (a := ((0,0) : Tri × Tri)) (b := (1,1))).of_isClosed_subset cl ?_
    rintro ⟨x,y⟩ ⟨a,c,e,f,g,h,_⟩
    have := Inside.sum x
    have := Inside.sum y
    change ((0 ≤ x.1 ∧ 0 ≤ x.2) ∧ (0 ≤ y.1 ∧ 0 ≤ y.2)) ∧
      ((x.1 ≤ 1 ∧ x.2 ≤ 1) ∧ (y.1 ≤ 1 ∧ y.2 ≤ 1))
    simp only at a c e f g h
    constructor <;> constructor <;> constructor <;> linarith [Inside.sum x, Inside.sum y]
  have H {p : Tri × Tri} (h : p ∈ S) : Inside p.1 ∧ Inside p.2 ∧ p.1 ≠ p.2 := by
    obtain ⟨a,c,e,f,g,h,i⟩ := h
    exact ⟨⟨hb.trans_le a,hb.trans_le c,hb.trans_le e⟩,
      ⟨hb.trans_le f,hb.trans_le g,hb.trans_le h⟩,fun eq => by rw [eq] at i; linarith⟩
  by_cases n : S.Nonempty
  · obtain ⟨p,hp,m⟩ := cp.exists_isMinOn n
      (f := fun p => triCost p.1 p.2) (fun p h =>
        (tri_cont (H h).1 (H h).2.1).continuousWithinAt)
    exact ⟨_,tri_pos (H hp).1 (H hp).2.1 (H hp).2.2,
      fun x y a c e f g h i => m (a := (x,y)) ⟨a,c,e,f,g,h,i⟩⟩
  exact ⟨1,one_pos,fun x y a c e f g h i => (n ⟨(x,y),a,c,e,f,g,h,i⟩).elim⟩

/-- A diagonal discrepancy has uniformly positive cost under a bounded
comparison to a uniformly interior trial point. -/
theorem triangle_uniform (hδ : 0 < δ) (hb : 0 < b) (hC : 0 < C) :
    ∃ ε > 0, ∀ x y z : Tri, Inside x → Inside y → Inside z →
      b ≤ z.1 → b ≤ z.2 → b ≤ rest z → triCost x z ≤ C → triCost y z ≤ C →
      δ ≤ x.1-y.1 → ε ≤ triCost x y := by
  obtain ⟨s,hs,H⟩ := middle_bound hδ hb hC
  obtain ⟨e,he,E⟩ := strict_uniform (show 0 < min δ s / 3 by positivity)
  refine ⟨min s e, by positivity, ?_⟩
  intro x y z hx hy hz a c d f g i
  rcases le_total s (triCost x y) with l | l
  · exact (min_le_left _ _).trans l
  obtain ⟨j,k⟩ := H x y z hx hy hz a c d f g i l
  refine (min_le_right _ _).trans ((E (blend x y) (blend y x) ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans (middle_le hx hy))
  all_goals
    obtain ⟨u,v,w⟩ := hx
    obtain ⟨U,V,W⟩ := hy
    try rw [blend_rest]
    try dsimp only [blend]
    linarith [min_le_left δ s,min_le_right δ s]

end SparseLaw.Flow
