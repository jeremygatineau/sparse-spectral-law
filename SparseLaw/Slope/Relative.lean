module

public import SparseLaw.Slope.BaseInverse

@[expose] public section


/-! # Multiplicative comparison on the two input lists

Matching zero flags and controlling the displacements of the positive
logarithms controls all ratios in the insertion formula. The bounds
are uniform in the distinguished mark, including the two ends.
-/
open MeasureTheory Set Real
open scoped BoundedContinuousFunction NNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert

structure Rel (e x y : ℝ) : Prop where
  x0 : 0 ≤ x
  y0 : 0 ≤ y
  up : x ≤ exp e * y
  down : y ≤ exp e * x

namespace Rel
variable {e f x y u v : ℝ}
lemma refl (he : 0 ≤ e) (hx : 0 ≤ x) : Rel e x x :=
  ⟨hx,hx,le_mul_of_one_le_left hx (one_le_exp he),le_mul_of_one_le_left hx (one_le_exp he)⟩

lemma exp_pair (h : |x-y| ≤ e) : Rel e (exp x) (exp y) := by
  obtain ⟨l,r⟩ := abs_le.mp h
  exact ⟨(exp_pos _).le,(exp_pos _).le,by rw [← exp_add,exp_le_exp]; linarith,
    by rw [← exp_add,exp_le_exp]; linarith⟩

lemma mono (h : Rel e x y) (l : e ≤ f) : Rel f x y :=
  ⟨h.x0,h.y0,h.up.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr l) h.y0),
    h.down.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr l) h.x0)⟩

lemma add (h : Rel e x y) (k : Rel e u v) : Rel e (x+u) (y+v) :=
  ⟨add_nonneg h.x0 k.x0,add_nonneg h.y0 k.y0,by rw [mul_add]; exact add_le_add h.up k.up,
    by rw [mul_add]; exact add_le_add h.down k.down⟩

lemma mul (h : Rel e x y) (k : Rel f u v) : Rel (e+f) (x*u) (y*v) :=
  ⟨mul_nonneg h.x0 k.x0,mul_nonneg h.y0 k.y0,by rw [exp_add,mul_mul_mul_comm]; gcongr
    <;> first | exact h.up | exact k.up | exact k.x0 | exact mul_nonneg (exp_pos _).le h.y0,
    by rw [exp_add,mul_mul_mul_comm]; gcongr
    <;> first | exact h.down | exact k.down | exact k.y0 | exact mul_nonneg (exp_pos _).le h.x0⟩

lemma div (h : Rel e x y) (k : Rel f u v) (i : 0 < u) (j : 0 < v) :
    Rel (e+f) (x/u) (y/v) := by
  refine ⟨div_nonneg h.x0 i.le,div_nonneg h.y0 j.le,?_,?_⟩
  · rw [exp_add, ← mul_div_assoc,div_le_div_iff₀ i j]
    exact (mul_le_mul h.up k.down j.le (mul_nonneg (exp_pos _).le h.y0)).trans_eq (by ring)
  · rw [exp_add, ← mul_div_assoc,div_le_div_iff₀ j i]
    exact (mul_le_mul h.down k.up i.le (mul_nonneg (exp_pos _).le h.x0)).trans_eq (by ring)

lemma log_bound (h : Rel e x y) (he : 0 ≤ e) : |log x-log y| ≤ e := by
  rcases h.x0.eq_or_lt with l|l
  · have a : y = 0 := le_antisymm (h.down.trans (by simp [← l])) h.y0
    simpa [a,← l] using he
  have p := pos_of_mul_pos_right (l.trans_le h.up) (exp_pos _).le
  have i := log_le_log l h.up
  have j := log_le_log p h.down
  rw [log_mul (exp_pos _).ne' p.ne',log_exp] at i
  rw [log_mul (exp_pos _).ne' l.ne',log_exp] at j
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma diff (h : Rel e x y) (he : 0 ≤ e) {M : ℝ} (hx : x ≤ M) (hy : y ≤ M) :
    |x-y| ≤ e*M := by
  have one {x y : ℝ} (p : 0 ≤ x) (a : x ≤ exp e*y) (b : x ≤ M) : x-y ≤ e*M := by
    have z : exp (-e)*x ≤ y := by
      rw [exp_neg, ← div_eq_inv_mul, div_le_iff₀ (exp_pos _),mul_comm y]
      exact a
    linarith only [z,mul_le_mul_of_nonneg_right (add_one_le_exp (-e)) p,
      mul_le_mul_of_nonneg_left b he]
  exact abs_le.mpr ⟨by linarith only [one h.y0 h.down hy],one h.x0 h.up hx⟩

lemma W_diff (h : Rel e x y) (he : 0 ≤ e) {M : ℝ} (hm : 0 ≤ M) :
    |W M x-W M y| ≤ M*(e+e) := by
  have i := add_pos_of_pos_of_nonneg one_pos h.x0
  have j := add_pos_of_pos_of_nonneg one_pos h.y0
  have p := h.div ((refl he zero_le_one).add h) i j
  rw [W,W,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg hm]
  apply mul_le_mul_of_nonneg_left _ hm
  simpa using p.diff (add_nonneg he he) ((div_le_one i).mpr (by linarith))
    ((div_le_one j).mpr (by linarith))

end Rel

namespace Probe
variable {base : Base} {P Q' : Probe base} {z y : ℝ × ℝ} {e t : ℝ}

structure Similar (P Q' : Probe base) (e : ℝ) (z y : ℝ × ℝ) : Prop where
  pos : 0 ≤ e
  price : Rel e P.q Q'.q
  same : Rel e z.1 y.1
  cross : Rel e z.2 y.2

theorem Similar.entries (h : Similar P Q' e z y) (ht : 0 < t) :
    Rel (3*e) (P.plus t z).1 (Q'.plus t y).1 ∧
    Rel (3*e) (P.minus t z).1 (Q'.minus t y).1 ∧
    Rel (4*e) (P.c t z) (Q'.c t y) ∧ Rel (3*e) (P.r t z) (Q'.r t y) := by
  have hd := base.dp
  have e0 := h.pos
  have v := h.same.add (Rel.refl e0 (div_pos ht hd).le)
  have d := (h.price.mono (show e ≤ e+e by linarith)).add (h.cross.mul v)
  have p := P.hq
  have q := Q'.hq
  have a := h.same.x0
  have b := h.same.y0
  have c := h.cross.x0
  have r := h.cross.y0
  have u := Rel.refl le_rfl ht.le
  have w := Rel.refl le_rfl hd.le
  simp only [plus,minus,A,B,Probe.c,Probe.r,LogInsert.same,LogInsert.cross,Q,V,one_mul,Probe.d]
  refine ⟨(v.div d (by positivity) (by positivity)).mono (by linarith),
    (h.cross.div d (by positivity) (by positivity)).mono (by linarith),
    ((h.price.mul u).div ((w.mul v).mul d) (by positivity) (by positivity)).mono (by linarith),
    ((u.mul h.cross).div (w.mul d) (by positivity) (by positivity)).mono (by linarith)⟩

end Probe
end SparseLaw.Slope.LogInsert
