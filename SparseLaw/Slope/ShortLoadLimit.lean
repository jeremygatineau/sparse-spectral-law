module

public import SparseLaw.Slope.ShortForcing

@[expose] public section


/-! # Dependence of the normalized forcing on the residual data -/
open MeasureTheory Set Filter Topology Real
noncomputable section
namespace SparseLaw.Slope.LogInsert.Skipped
variable {P R : Skipped} {e : ℝ} {z y : Residual}

lemma Match.diagonal (h : Match P R e z y) (u : ℝ) :
    Rel (3*e) (P.diag u z) (R.diag u y) := by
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
  simp only [diag,Q,V,one_mul]
  exact (h.price.div r (by positivity) (by positivity)).mono (by linarith)

lemma Match.load_change (h : Match P R e z y) (u : ℝ) :
    |P.load u z - R.load u y| ≤ 16*e := by
  have m := h.pos
  have t := (h.entries u).2.2.2.mul (h.diagonal u)
  have k (P : Skipped) (z : Residual) (s : 0 ≤ z.1.1) (r : 0 ≤ z.1.2) :
      P.b u z * P.diag u z ≤ 1 := by
    obtain ⟨a,b,j⟩ := P.range u s r
    exact (mul_le_of_le_one_right b (P.diag_le u s r).2).trans (by linarith)
  have w := t.diff (by positivity) (k P z h.same.x0 h.cross.x0) (k R y h.same.y0 h.cross.y0)
  rw [load,load,← mul_sub,abs_mul,abs_neg,abs_of_pos two_pos]
  linarith

theorem Perturb.forcing (h : Perturb P R e) :
    ‖P.forcing.val-R.forcing.val‖ ≤ 66*e := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro u
  let w : Reading 2 16 := ⟨fun P => P.load u,fun P => P.ml _,by norm_num,by norm_num,
    fun P _ => P.load_le _,fun t => t.load_change u⟩
  exact (h.evaluate w).trans_eq (by ring)

end SparseLaw.Slope.LogInsert.Skipped
