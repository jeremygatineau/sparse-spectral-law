module

public import SparseLaw.Slope.Relative

@[expose] public section


/-! # Uniform dependence on log inputs

Only the value of the signed operator needs comparison on the C¹ unit
ball. For the differentiated bound it suffices to compare two fixed
tests, the harmonic function and the auxiliary weight.
-/
open MeasureTheory Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert

lemma Rel.kernel_rel {e x y : ℝ} (h : Rel e x y) (he : 0 ≤ e) {d : ℝ} (hd : 0 < d)
    {z : ℝ} (hz : 0 ≤ z) : Rel (3*e) (kernel d x z) (kernel d y z) := by
  have p := h.mul (Rel.refl le_rfl hz)
  have i := (Rel.refl (show 0 ≤ e+0+(0:ℝ) by linarith) zero_le_one).add
    (p.div (Rel.refl le_rfl hd.le) hd hd)
  have l := h.x0
  have r := h.y0
  unfold kernel
  rw [sq,sq]
  exact (p.div (i.mul i) (by positivity) (by positivity)).mono (by linarith)

lemma Rel.harmonic {e x y : ℝ} (h : Rel e x y) (he : 0 ≤ e) (b : Base) :
    Rel (3*e) (b.h x).toReal (b.h y).toReal := by
  have le {x y : ℝ} (a : Rel e x y) : (b.h x).toReal ≤ exp (3*e)*(b.h y).toReal := by
    have m : Measurable (fun z => ENNReal.ofReal (kernel b.d y z)) := by unfold kernel; fun_prop
    have u : b.h x ≤ ENNReal.ofReal (exp (3*e))*b.h y := by
      unfold Base.h H
      rw [← lintegral_const_mul _ m]
      apply lintegral_mono_ae
      filter_upwards [b.law.nonneg] with z hz
      rw [← ENNReal.ofReal_mul (exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (a.kernel_rel he b.dp hz).up
    have l := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (b.hf a.y0)) u
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le] at l
  exact ⟨ENNReal.toReal_nonneg,ENNReal.toReal_nonneg,le h,le ⟨h.y0,h.x0,h.down,h.up⟩⟩

namespace Probe
variable {base : Base} {P Q : Probe base} {z y : ℝ × ℝ} {e t : ℝ}

lemma diff_mul {a b x y A B : ℝ} (ha : |a| ≤ 1) (hy : |y| ≤ B)
    (h : |a-b| ≤ A) {C : ℝ} (k : |x-y| ≤ C) : |a*x-b*y| ≤ C+A*B := by
  rw [show a*x-b*y = a*(x-y)+(a-b)*y by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans k
  · rw [abs_mul]
    exact mul_le_mul h hy (abs_nonneg _) ((abs_nonneg _).trans h)

lemma sum_error {a b c d k l : ℝ} (h : |a-b| ≤ k) (g : |c-d| ≤ l) :
    |a+c-(b+d)| ≤ k+l ∧ |a-c-(b-d)| ≤ k+l := by
  constructor
  · rw [show a+c-(b+d) = a-b+(c-d) by ring]
    exact (abs_add_le _ _).trans (add_le_add h g)
  · rw [show a-c-(b-d) = a-b-(c-d) by ring]
    exact (abs_sub _ _).trans (add_le_add h g)

theorem Similar.bounds (h : Similar P Q e z y) (ht : 0 < t) :
    (∀ f : C1, ‖f‖ ≤ 1 → |P.test f.val t z - Q.test f.val t y| ≤ 14*base.d*e) ∧
    |P.J t z-Q.J t y| ≤ 34*(base.d:ℝ)^2*e ∧
    ∀ M ≥ 0, |kernelW P.d P.q M t z.1 z.2 - kernelW Q.d Q.q M t y.1 y.2| ≤
      20*(1+M)*e := by
  obtain ⟨a,b,c,r⟩ := h.entries ht
  obtain ⟨l,k,s⟩ := P.weight ht ⟨h.same.x0,h.cross.x0⟩
  obtain ⟨l',k',s'⟩ := Q.weight ht ⟨h.same.y0,h.cross.y0⟩
  have i : P.c t z ≤ 1 := by linarith
  have j : P.r t z ≤ 1 := by linarith
  have i' : Q.c t y ≤ 1 := by linarith
  have j' : Q.r t y ≤ 1 := by linarith
  have I : |P.c t z| ≤ 1 := by rwa [abs_of_nonneg l]
  have J : |P.r t z| ≤ 1 := by rwa [abs_of_nonneg k]
  have ep := h.pos
  have D := base.dp
  have p := c.diff (by positivity) i i'
  have q := (r.mono (show 3*e ≤ 4*e by linarith)).diff (by positivity) j j'
  refine ⟨?_,?_,?_⟩
  · intro f hf
    have F (u : ℝ) : |f.val u| ≤ 1 := (f.val.norm_coe_le_norm _).trans (f.val_le.trans hf)
    have g {x y : ℝ} (v : Rel (3*e) x y) :
        |f.val (log x) - f.val (log y)| ≤ 3*e := by
      have w := (C1.lip hf).dist_le_mul (log x) (log y)
      simp only [Real.dist_eq,NNReal.coe_one,one_mul] at w
      exact w.trans (v.log_bound (by positivity))
    have u := (sum_error (diff_mul I (F _) p (g a)) (diff_mul J (F _) q (g b))).2
    simp only [test,x,Probe.y,d,← mul_sub,abs_mul,abs_of_pos D]
    exact (mul_le_mul_of_nonneg_left u D.le).trans_eq (by ring)
  · have U := (c.mul c).mul (a.harmonic (by positivity) base)
    have V := ((r.mul r).mul (b.harmonic (by positivity) base)).mono
      (show 3*e+3*e+3*(3*e) ≤ 4*e+4*e+3*(3*e) by linarith)
    have u := U.diff (by positivity)
      (mul_le_of_le_one_left ENNReal.toReal_nonneg ((mul_le_of_le_one_right l i).trans i) |>.trans (base.h_le a.x0))
      (mul_le_of_le_one_left ENNReal.toReal_nonneg ((mul_le_of_le_one_right l' i').trans i') |>.trans (base.h_le a.y0))
    have v := V.diff (by positivity)
      (mul_le_of_le_one_left ENNReal.toReal_nonneg ((mul_le_of_le_one_right k j).trans j) |>.trans (base.h_le b.x0))
      (mul_le_of_le_one_left ENNReal.toReal_nonneg ((mul_le_of_le_one_right k' j').trans j') |>.trans (base.h_le b.y0))
    have R := (sum_error u v).1
    unfold Probe.J
    simp only [Probe.d,sq,mul_assoc,← mul_add,← mul_sub,abs_mul,abs_of_pos D]
    refine le_trans ?_ (show (base.d:ℝ) * ((4*e+4*e+3*(3*e))*base.d + (4*e+4*e+3*(3*e))*base.d) ≤ _ from le_of_eq (by ring))
    simpa only [Probe.c,Probe.r,mul_assoc] using (mul_le_mul_of_nonneg_left R D.le)
  · intro M m
    have W1 {x : ℝ} (x0 : 0 ≤ x) : |W M x| ≤ 1+M := by
      have w := W_bounds m x0
      rw [abs_of_nonneg (zero_le_one.trans w.1)]; exact w.2
    have u := (sum_error (diff_mul I (W1 a.y0) p (a.W_diff (by positivity) m))
      (diff_mul J (W1 b.y0) q (b.W_diff (by positivity) m))).1
    exact u.trans (by linarith [mul_nonneg ep m])

end Probe
end SparseLaw.Slope.LogInsert
