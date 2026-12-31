module

public import SparseLaw.Slightly.Vertex
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section


/-! # Comparison on a three-coordinate simplex

We use the monotone gradient directly. A bounded comparison with an interior
trial point bounds the ratios of the three products p(1-p). This excludes
noncorner boundary limits. Strict monotonicity on the middle third of the
segment then gives a uniform comparison even for sequences tending to corners.
-/
open Filter Topology Set
noncomputable section
namespace SparseLaw.Flow
open Slightly

/-- One coordinate's contribution to the symmetric gradient comparison. -/
def gradCost (a b : ℝ) := (a-b)*(slope a - slope b)

/-- Three coordinates with the third implicit. -/
abbrev Tri := ℝ × ℝ

def rest (x : Tri) := 1-x.1-x.2
def Inside (x : Tri) := 0 < x.1 ∧ 0 < x.2 ∧ 0 < rest x
def triCost (x y : Tri) :=
  gradCost x.1 y.1 + gradCost x.2 y.2 + gradCost (rest x) (rest y)

variable {x y z : Tri}

theorem tri_pos (hx : Inside x) (hy : Inside y) (h : x ≠ y) : 0 < triCost x y := by
  unfold Inside rest at hx hy
  exact slope_mono hx.1 hx.2.1 (by linarith [hx.2.2]) hy.1 hy.2.1 (by linarith [hy.2.2])
    (not_and_or.mp (fun e => h (Prod.ext e.1 e.2)))

theorem tri_nn (hx : Inside x) (hy : Inside y) : 0 ≤ triCost x y := by
  by_cases e : x = y
  · simp [e, triCost, gradCost]
  exact (tri_pos hx hy e).le

/-- Splitting a coordinate increases the comparison. -/
theorem split_grad {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b < 1)
    (hc : 0 < c) (hd : 0 < d) (hcd : c+d < 1) :
    gradCost (a+b) (c+d) ≤ gradCost a c + gradCost b d := by
  have h := tri_nn (x := (a,b)) (y := (c,d)) ⟨ha,hb,by unfold rest; dsimp; linarith⟩
    ⟨hc,hd,by unfold rest; dsimp; linarith⟩
  simp only [triCost, rest, gradCost, Slightly.slope] at h ⊢
  rw [show (1-a-b)*(1-(1-a-b)) = (a+b)*(1-(a+b)) by ring,
      show (1-c-d)*(1-(1-c-d)) = (c+d)*(1-(c+d)) by ring] at h
  linarith

def blend (x y : Tri) : Tri := ((2*x.1+y.1)/3,(2*x.2+y.2)/3)

lemma blend_rest (x y : Tri) : rest (blend x y) = (2*rest x+rest y)/3 := by
  simp only [rest, blend]; ring

lemma blend_inside (hx : Inside x) (hy : Inside y) : Inside (blend x y) := by
  unfold Inside at *
  rw [blend_rest]
  dsimp only [blend]
  exact ⟨by linarith [hx.1,hy.1],by linarith [hx.2.1,hy.2.1],by linarith [hx.2.2,hy.2.2]⟩

lemma middle_le (hx : Inside x) (hy : Inside y) :
    triCost (blend x y) (blend y x) ≤ triCost x y := by
  have a := tri_nn hx (blend_inside hx hy)
  have b := tri_nn (blend_inside hy hx) hy
  have c := tri_nn (blend_inside hx hy) (blend_inside hy hx)
  simp only [triCost, gradCost, blend_rest] at a b c ⊢
  simp only [blend] at a b c ⊢
  linarith


def mixCoord (t a b c : ℝ) := (1-t)*((a+b)/2)+t*c

def mixTri (t : ℝ) (x y z : Tri) : Tri :=
  (mixCoord t x.1 y.1 z.1, mixCoord t x.2 y.2 z.2)

lemma mix_rest (t : ℝ) (x y z : Tri) :
    rest (mixTri t x y z) = mixCoord t (rest x) (rest y) (rest z) := by
  simp only [rest, mixTri, mixCoord]; ring

lemma mix_inside {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hx : Inside x) (hy : Inside y) (hz : Inside z) : Inside (mixTri t x y z) := by
  have h {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 0 < mixCoord t a b c := by
    unfold mixCoord
    have := sub_pos.mpr ht'
    positivity
  refine ⟨h hx.1 hy.1 hz.1,h hx.2.1 hy.2.1 hz.2.1,?_⟩
  rw [mix_rest]; exact h hx.2.2 hy.2.2 hz.2.2

private lemma mix_id (t a b c : ℝ) :
    let u := mixCoord t a b c
    (1-t)/2 * (gradCost a u + gradCost b u) + t * gradCost u c =
      ((1-t)/2)^2 * gradCost a b + t*((1-t)/2) * (gradCost a c + gradCost b c) := by
  simp only [gradCost, mixCoord]
  ring

/-- The barycentric identity controls the comparison with the trial even when
the original endpoints approach different corners. -/
lemma mix_le {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hx : Inside x) (hy : Inside y) (hz : Inside z) :
    t * triCost (mixTri t x y z) z ≤ ((1-t)/2)^2 * triCost x y +
      t*((1-t)/2) * (triCost x z + triCost y z) := by
  have hu := mix_inside ht ht' hx hy hz
  have h := mul_nonneg (show 0 ≤ (1-t)/2 by linarith)
    (add_nonneg (tri_nn hx hu) (tri_nn hy hu))
  simp only [triCost, mix_rest] at h ⊢
  simp only [mixTri] at h ⊢
  linarith only [h, mix_id t x.1 y.1 z.1, mix_id t x.2 y.2 z.2,
    mix_id t (rest x) (rest y) (rest z)]

end SparseLaw.Flow
