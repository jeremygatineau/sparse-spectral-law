module

public import SparseLaw.Slope.SkippedAction
public import SparseLaw.Slope.LogCompare
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Relative changes of both residuals, degree, price and length -/
open MeasureTheory Set Filter Topology Real
noncomputable section
namespace SparseLaw.Slope.LogInsert.Skipped

structure Bounded (K : ℝ) (f : Test) : Prop where
  nn : 0 ≤ K
  bound : ∀ u, |f u| ≤ K
  lip : ∀ u v, |f u - f v| ≤ K*|u-v|

structure Match (P R : Skipped) (e : ℝ) (z y : Residual) : Prop where
  pos : 0 ≤ e
  degree : Rel e P.d R.d
  price : Rel e P.q R.q
  same : Rel e z.1.1 y.1.1
  cross : Rel e z.1.2 y.1.2
  length : Rel e z.2 y.2

variable {P R : Skipped} {e K : ℝ} {z y : Residual} {f : Test}

lemma Match.entries (h : Match P R e z y) (u : ℝ) :
    |P.x u z - R.x u y| ≤ 4*e ∧ |P.y u z - R.y u y| ≤ 4*e ∧
    Rel (5*e) (P.c u z) (R.c u y) ∧ Rel (5*e) (P.b u z) (R.b u y) := by
  have d := P.dp
  have l := R.dp
  have p := P.qp
  have q := R.qp
  have a := h.same.x0
  have b := h.same.y0
  have i := h.cross.x0
  have j := h.cross.y0
  have m := h.pos
  have t := Rel.refl le_rfl (exp_pos u).le
  have v := h.same.add ((t.div h.degree d l).mono (by linarith))
  have r := (h.price.mono (show e ≤ e+e by linarith)).add (h.cross.mul v)
  simp only [x,Skipped.y,A,B,c,Skipped.b,LogInsert.same,LogInsert.cross,Q,V,one_mul]
  exact ⟨((h.length.mul (v.div r (by positivity) (by positivity))).mono
    (show e+(e+(e+e)) ≤ 4*e by linarith)).log_bound (by positivity),
    ((h.length.mul (h.cross.div r (by positivity) (by positivity))).mono
    (show e+(e+(e+e)) ≤ 4*e by linarith)).log_bound (by positivity),
    ((h.price.mul t).div ((h.degree.mul v).mul r) (by positivity) (by positivity)).mono (by linarith),
    ((t.mul h.cross).div (h.degree.mul r) (by positivity) (by positivity)).mono (by linarith)⟩

def entry (P : Skipped) (j : Bool) (f : Test) (u : ℝ) (z : Residual) :=
  if j then P.eval 2 f u z else P.c u z*f (P.x u z) - P.b u z*f (P.y u z)

lemma measured (P : Skipped) (j : Bool) (f : Test) (u : ℝ) : Measurable (P.entry j f u) := by
  cases j
  · unfold entry
    simp only [Bool.false_eq_true,↓reduceIte]
    unfold c b x y A B same cross Q V; fun_prop
  · exact P.meval _ _ _

lemma entry_bound (h : Bounded K f) (j : Bool) (u : ℝ) (hs : 0 ≤ z.1.1) (hr : 0 ≤ z.1.2) :
    |P.entry j f u z| ≤ 2*K := by
  obtain ⟨a,b,m⟩ := P.range u hs hr
  have g {t : ℝ} (p : 0 ≤ t) (l : t ≤ 1) (v : ℝ) : |t * f v| ≤ K := by
    rw [abs_mul,abs_of_nonneg p]
    exact (mul_le_of_le_one_left (abs_nonneg _) l).trans (h.bound _)
  rw [two_mul]
  cases j
  · exact (abs_sub _ _).trans (add_le_add (g a (by linarith) _) (g b (by linarith) _))
  · exact (abs_add_le _ _).trans (add_le_add
      (g (sq_nonneg (P.c u z)) (pow_le_one₀ a (by linarith)) _)
      (g (sq_nonneg (P.b u z)) (pow_le_one₀ b (by linarith)) _))

lemma Match.estimate (h : Match P R e z y) (k : Bounded K f) (j : Bool) (u : ℝ) :
    |P.entry j f u z - R.entry j f u y| ≤ 28*K*e := by
  obtain ⟨x,y',c,b⟩ := h.entries u
  have p := h.pos
  obtain ⟨_,_,a⟩ := P.range u h.same.x0 h.cross.x0
  obtain ⟨_,_,r⟩ := R.range u h.same.y0 h.cross.y0
  have cv := c.x0
  have bv := b.x0
  have cy := c.y0
  have by' := b.y0
  have g {v w s t : ℝ} (l : Rel (5*e) v w) (i : v ≤ 1) (m : w ≤ 1)
      (d : |s-t| ≤ 4*e) :
      |v*f s-w*f t| ≤ 14*K*e ∧ |v^2*f s-w^2*f t| ≤ 14*K*e := by
    have f' := (k.lip s t).trans (mul_le_mul_of_nonneg_left d k.nn)
    have z := Probe.diff_mul (show |v| ≤ 1 by rwa [abs_of_nonneg l.x0]) (k.bound _)
      (l.diff (by positivity) i m) f'
    have q := l.mul l
    rw [← sq,← sq] at q
    have j := q.diff (by positivity) (pow_le_one₀ l.x0 i) (pow_le_one₀ l.y0 m)
    have t' := Probe.diff_mul (show |v^2| ≤ 1 by
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ l.x0 i) (k.bound _) j f'
    exact ⟨by linarith only [z,mul_nonneg k.nn p],by linarith only [t']⟩
  obtain ⟨i,l⟩ := g c (by linarith) (by linarith) x
  obtain ⟨m,n⟩ := g b (by linarith) (by linarith) y'
  cases j
  · exact (Probe.sum_error i m).2.trans_eq (by ring)
  · exact (Probe.sum_error l n).1.trans_eq (by ring)

end SparseLaw.Slope.LogInsert.Skipped
