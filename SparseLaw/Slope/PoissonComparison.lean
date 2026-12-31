module

public import SparseLaw.Slope.RetainedReading

@[expose] public section


/-! # Perturbations at any fixed supercritical degree

Compare degree and price together, replace the independent length,
then replace the two sums. Finally restore the normalizing factor.
-/
open MeasureTheory Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert
open PoissonLaw Survival

namespace Lists
structure Near (D L : Lists) (e : ℝ) : Prop where
  nn : 0 ≤ e
  d : Rel e D.d L.d
  q : Rel e D.q L.q
  length : Close D.gain.law L.gain.law e
  sums : Close D.inputs L.inputs e
  mass : |D.scale-L.scale| ≤ e
end Lists

namespace Skipped.Reading
variable {A B e : ℝ} (k : Reading A B) {D L : Lists} (h : D.Near L e)

include h in
lemma length_change (z : ℝ × ℝ) (s : 0 ≤ z.1) (t : 0 ≤ z.2) :
    |k.atLength D.data D.gain z-k.atLength L.data L.gain z| ≤ B*e+B*e := by
  refine (abs_sub_le _ (k.atLength L.data D.gain z) _).trans (add_le_add ?_ ?_)
  · rw [atLength,atLength,← integral_sub (k.keep_int D.data D.gain z s t)
      (k.keep_int L.data D.gain z s t),← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := B*e) ?_).trans_eq (by simp)
    filter_upwards [D.gain_pos] with y p
    exact k.keep_change (P := D.data) (R := L.data) (z := (z,y)) (y := (z,y))
      ⟨h.nn,h.d,h.q,Rel.refl h.nn s,Rel.refl h.nn t,Rel.refl h.nn p.le⟩
  refine h.length (k.nn.trans k.le) (fun y => k.keep L.data (z,y))
    ((k.keep_meas _).comp measurable_prodMk_left) (fun _ _ => k.keep_bound _ _ s t) ?_
  intro δ i x y v
  exact k.keep_change ⟨i,Rel.refl i L.dp.le,Rel.refl i L.hq.le,Rel.refl i s,Rel.refl i t,v⟩

lemma pair_change (L : Lists) (δ : ℝ) (i : 0 ≤ δ) (x y : ℝ × ℝ)
    (p : Rel δ x.1 y.1) (q : Rel δ x.2 y.2) :
    |k.atLength L.data L.gain x-k.atLength L.data L.gain y| ≤ B*δ := by
  rw [atLength,atLength,← integral_sub (k.keep_int L.data L.gain x p.x0 q.x0)
    (k.keep_int L.data L.gain y p.y0 q.y0),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := B*δ) ?_).trans_eq (by simp)
  filter_upwards [L.gain_pos] with z l
  exact k.keep_change (P := L.data) (R := L.data) (z := (x,z)) (y := (y,z))
    ⟨i,Rel.refl i L.dp.le,Rel.refl i L.hq.le,p,q,Rel.refl i l.le⟩

include h in
lemma full_change : |k.full D-k.full L| ≤ 4*B*e := by
  let F := k.atLength L.data L.gain
  have u : |k.full D-∫ z, F z ∂D.pair| ≤ B*e+B*e := by
    rw [full,← integral_sub (k.length_int D.data D D.gain) (k.length_int L.data D L.gain),
      ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (C := B*e+B*e)
      (D.pair_nn.mono fun z v => k.length_change h z v.1 v.2)).trans_eq (by simp)
  have v : |(∫ z, F z ∂D.pair)-k.full L| ≤ B*(e+e) :=
    Close.prod h.sums h.sums D.nn L.nn D.nn L.nn (k.nn.trans k.le)
      (k.length_meas L.data L.gain) (k.length_bound L.data L.gain) (k.pair_change L)
  exact (abs_sub_le _ _ _).trans ((add_le_add u v).trans_eq (by ring))

include h in
theorem comparison :
    |(∫ z, k.run D.data z ∂D.data.μ)-(∫ z, k.run L.data z ∂L.data.μ)| ≤
      B*((1+4*L.scale)*e) := by
  rw [k.eval_full D,k.eval_full L]
  have l : |D.scale*k.full D-L.scale*k.full D| ≤ e*B := by
    rw [← sub_mul,abs_mul]
    exact mul_le_mul h.mass (k.full_bound D) (abs_nonneg _) h.nn
  have r : |L.scale*k.full D-L.scale*k.full L| ≤ L.scale*(4*B*e) := by
    rw [← mul_sub,abs_mul,abs_of_pos L.sp]
    exact mul_le_mul_of_nonneg_left (k.full_change h) L.sp.le
  exact (abs_sub_le _ _ _).trans ((add_le_add l r).trans_eq (by ring))

end Skipped.Reading
end SparseLaw.Slope.LogInsert
