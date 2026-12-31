module

public import SparseLaw.Slope.ConditionalJetStrong
public import SparseLaw.Slope.ConditionalJetRead

@[expose] public section


/-! # Divided differences of the bounded radial fraction -/
open MeasureTheory Filter Set Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet
open Stationary.Tree Parameters Slope.Survival.Corner.Trial AmplitudeEdge

variable {I : Type} {P : I → Parameters} {l : Filter (Node I)}
  {k : ℕ} {u : Node I → Ω → ℝ}

lemma reciprocal (H : Regular k P l u) (p : ∀ᶠ i in l, ∀ᵐ w ∂(base P i).env, 1 ≤ u i w) :
    Regular k P l (fun i w => (u i w)⁻¹) := by
  have m (i) : Measurable (fun w => (u i w)⁻¹) := (H.tame.meas i).inv
  have T : Tame (base P) l (fun i w => (u i w)⁻¹) := by
    refine ⟨m,fun j h => ⟨1,zero_le_one,?_⟩⟩
    filter_upwards [p] with i a
    have b : ∀ᵐ w ∂(base P i).env, |(u i w)⁻¹| ≤ 1 := by
      filter_upwards [a] with w c
      rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans c))]
      exact inv_le_one_of_one_le₀ c
    have v : MemLp (fun w => (u i w)⁻¹) j (base P i).env :=
      MemLp.of_bound (m i).aestronglyMeasurable 1 b
    have e : ∀ᵐ w ∂(base P i).env, ‖v.toLp _ w‖ ≤ 1 := by
      filter_upwards [b,v.coeFn_toLp] with w t r
      rw [r]
      exact t
    have r := Lp.norm_le_of_ae_bound zero_le_one e
    rw [Lp.norm_toLp] at r
    exact ⟨v,by simpa [measureUnivNNReal] using! r⟩
  clear m
  induction k generalizing I with
  | zero => exact T
  | succ n ih =>
    have L := ih H.2.1 (left.eventually p) (T.comp left)
    have R := ih H.2.2.1 (right.eventually p) (T.comp (φ := active) right)
    refine ⟨T,L,R,(((Regular.const (-1)).mul H.2.2.2).mul (L.mul R)).congr
      (fun i => (((H.tame.meas _).inv.sub (H.tame.meas _).inv).const_mul _)) ?_⟩
    filter_upwards [left.eventually p,right.eventually p] with i a b
    filter_upwards [a,b] with y h j
    have g := zero_lt_one.trans_le h
    have q := zero_lt_one.trans_le j
    simp only [diff,Function.comp_apply]
    field_simp
    ring

theorem regular_average (H : Regular k P l u) :
    ∀ᶠ C in atTop, ∃ s ∈ l, ∀ i A, (∀ x ∈ A, (i,x) ∈ s) →
      BddSlopes C k A (fun x => ∫ w, u (i,x) w ∂(P i).env) := by
  have v {I : Type} {P : I → Parameters} {l : Filter (Node I)}
      {u : Node I → Ω → ℝ} (a : Tame (base P) l u) :
      ∀ᶠ C in atTop, ∀ᶠ i in l, Integrable (u i) (base P i).env ∧
        |∫ w, u i w ∂(base P i).env| ≤ C := by
    obtain ⟨B,_,e⟩ := a.control 1 le_rfl
    filter_upwards [eventually_ge_atTop B] with C h
    filter_upwards [a.integrable,e] with i f t
    have j := abs_moment_le t.1 (le_refl 1)
    simp only [pow_one] at j
    exact ⟨f,j.trans (t.2.trans h)⟩
  induction k generalizing I with
  | zero => exact (v H).mono fun _ h => ⟨_,h,fun i A e x hx => (e x hx).2⟩
  | succ n ih =>
    filter_upwards [v H.1,ih H.2.2.2] with C a ⟨s,b,h⟩
    obtain ⟨t,c,g⟩ := nodes b
    refine ⟨_,inter_mem a c,fun i A e => ⟨fun x hx => (e x hx).1.2,fun x hx => ?_⟩⟩
    refine (h (i,x) (A \ {x}) (fun y hy => g _ (e x hx).2 (e y hy.1).2 hy.2)).congr ?_
    intro y hy
    simp only [diff,base,active,anchor,slope_def_field,integral_const_mul]
    rw [integral_sub (show Integrable (u (i,y)) (P i).env from (e y hy.1).1.1)
      (show Integrable (u (i,x)) (P i).env from (e x hx).1.1),div_eq_inv_mul]

namespace Family
variable {D : ℝ≥0} (R : Family D)

def expected (i : Node (Degree D)) := ∫ z, observe (R.Y i) (R.t i) z ∂(base degree i).env

theorem observable (h : 1 < (D:ℝ)) (k : ℕ) :
    Regular k degree (near D) (fun i => observe (R.Y i) (R.t i)) := by
  obtain ⟨U,V⟩ := R.regular h k
  have A := U.side cap true
  have B := U.side cap false
  have M := (V.mul A).mul B
  have g := (Regular.const 1).add M
  have z := reciprocal g (by
    filter_upwards [R.actual,R.small] with i a t
    filter_upwards [(base degree i).sums_nn a.data.2.1] with y b
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg t.1 (b true _)) (b false _)))
  unfold observe flux
  simp only [div_eq_mul_inv]
  exact M.mul z

theorem bounded (h : 1 < (D:ℝ)) (k : ℕ) :
    ∃ η > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ i : Degree D,
      BddSlopes C k (Icc 0 η) (fun x => R.expected (i,x)) ∧
      ∀ x ∈ Icc 0 η, Chosen i.property.1 D x (R.Y (i,x)) (R.t (i,x)) (R.δ (i,x)) := by
  obtain ⟨C,p,s,u,v⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (regular_average (R.observable h k))).exists
  obtain ⟨η,b,t⟩ := uniform_interval (inter_mem u R.actual)
  exact ⟨η,b,C,p,fun i => ⟨v i _ (fun x hx => (t i x hx).1),fun x hx => (t i x hx).2⟩⟩

end Family
end SparseLaw.Slightly.ConditionalJet
