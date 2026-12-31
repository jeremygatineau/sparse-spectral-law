module

public import SparseLaw.Slope.Transport

@[expose] public section


/-! # Absorbing the change of the insertion intensity

The transformed equation has right hand side G + (1−d/d′)u.
The same lower bound controls both u and its difference from the
solution with multiplier one. No additional inverse is needed.
-/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Base
variable (b c : Base)

lemma shifted_system {f : C1} (h : c.probe.system 1 f = c.probe.forcing) :
    let u := f.shift (log (b.scaleMark c))
    (b.anchored c).system 1 u = (b.anchored c).forcing + (1-(b.rate c)⁻¹) • u := by
  let u := f.shift (log (b.scaleMark c))
  let P := b.anchored c
  have eq : u - b.rate c • P.operator u = b.rate c • P.forcing := by
    rw [show b.rate c • P.operator u = _ from (b.transport c f).symm,
      show b.rate c • P.forcing = _ from (b.transport_forcing c).symm,← h,c.system_apply,one_smul]
    rfl
  apply C1.ext
  intro x
  have i : u.val x - b.rate c * (P.operator u).val x = b.rate c * P.forcing.val x :=
    congrArg (fun g : C1 => g.val x) eq
  change (P.system 1 u).val x = P.forcing.val x + (1-(b.rate c)⁻¹)*u.val x
  rw [Probe.system_val,one_mul]
  have k := b.rate_pos c
  field_simp
  linarith only [i]

private lemma absorb {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f g y : X) {C B t : ℝ} (c : 0 < C)
    (e : C*|t| ≤ 1/2) (a : ‖y‖ ≤ B)
    (w : ‖f‖ ≤ C*‖y + t • f‖) (R : ‖f-g‖ ≤ C*‖y + t • f-y‖) :
    ‖f-g‖ ≤ C*|t| *(2*C*B) := by
  have k := (norm_add_le y (t • f)).trans (add_le_add a le_rfl)
  rw [norm_smul,Real.norm_eq_abs] at k
  have bound : ‖f‖ ≤ 2*C*B := by
    linarith only [w.trans (mul_le_mul_of_nonneg_left k c.le),
      mul_le_mul_of_nonneg_right e (norm_nonneg f)]
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,← mul_assoc] at R
  exact R.trans (mul_le_mul_of_nonneg_left bound (by positivity))

theorem variable_response {ι : Type} {l : Filter ι} (P : ι → Probe b)
    (H : ∀ δ > 0, ∀ᶠ i in l, b.Tracks (P i) δ) {r : ι → ℝ} (L : Tendsto r l (𝓝 0))
    {f : ι → C1} (F : ∀ᶠ i in l, (P i).system 1 (f i) = (P i).forcing + r i • f i) :
    ∃ k : C1, b.probe.system 1 k = b.probe.forcing ∧ Tendsto (fun i => (f i).val) l (𝓝 k.val) := by
  obtain ⟨k,K,g,G,V⟩ := b.response_limit P H
  obtain ⟨δ,p,C,c,T⟩ := b.nearby_lower
  have A : Tendsto (fun i => C*|r i|) l (𝓝 0) := by simpa using L.abs.const_mul C
  have w : Tendsto (fun i => (f i).val - (g i).val) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun i => C*|r i| *(2*C*(2*b.d))) l (𝓝 0)
      from by simpa using A.mul_const (2*C*(2*b.d)))
    filter_upwards [G,F,H δ p,A.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i j h t e
    have D := T (P i) t.1 1 ⟨zero_le_one,le_rfl⟩
    have sub {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
        (T : X →L[ℝ] X) (x y : X) : T (x-y) = T x-T y := map_sub _ _ _
    have m : (P i).system 1 (f i-g i) =
        (P i).system 1 (f i)-(P i).system 1 (g i) := sub (X := C1) _ _ _
    have A := D (f i)
    have B := D (f i-g i)
    rw [h] at A
    rw [m,h,j] at B
    have z := absorb (X := C1) (C := C) (t := r i) (B := 2*(b.d:ℝ))
      (f i) (g i) (P i).forcing c e.le (P i).forcing_bound A B
    exact ((f i-g i).val_le).trans z
  refine ⟨k,K,?_⟩
  simpa only [zero_add,sub_add_cancel] using w.add V

lemma undo_shift {ι : Type} {l : Filter ι} {s : ι → ℝ} {f : ι → C1} {k : C1}
    (S : Tendsto s l (𝓝 0)) (H : Tendsto (fun i => ((f i).shift (s i)).val) l (𝓝 k.val)) :
    Tendsto (fun i => (f i).val) l (𝓝 k.val) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at H ⊢
  have V := H.add (S.abs.const_mul ‖k.slope‖)
  rw [abs_zero,mul_zero,add_zero] at V
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) V
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x => ?_
  refine (norm_sub_le_norm_sub_add_norm_sub _ (k.val (x-s i)) _).trans (add_le_add ?_ ?_)
  · have h := (((f i).shift (s i)).val-k.val).norm_coe_le_norm (x-s i)
    change ‖(f i).val (x-s i+s i) - k.val (x-s i)‖ ≤ _ at h
    rwa [sub_add_cancel] at h
  have w := diff_bound (K := ‖k.slope‖₊) k.deriv (fun _ => k.slope.norm_coe_le_norm _) (x-s i) x
  simpa only [Real.norm_eq_abs,sub_right_comm,sub_self,zero_sub,abs_neg,coe_nnNorm] using w

end SparseLaw.Slope.LogInsert.Base
