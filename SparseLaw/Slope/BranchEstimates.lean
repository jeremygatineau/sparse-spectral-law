module

public import SparseLaw.Slope.BranchOperator
public import SparseLaw.Slope.LogBound

@[expose] public section


/-! # Two weighted estimates for shortened lists -/
open MeasureTheory Set Filter Topology Real
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Branch
variable {Ω : Type} [MeasurableSpace Ω] (P : Branch Ω)

lemma error {x a γ e : ℝ} (hg : γ ∈ Icc (0:ℝ) 1) (h : |x - γ*a| ≤ e) :
    |x| ≤ e + |a| := by
  have i := abs_sub_le x (γ*a) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg hg.1] at i
  exact i.trans (add_le_add h (mul_le_of_le_one_left (abs_nonneg _) hg.2))

lemma weighted (f w : Test) {l δ A : ℝ} (lp : 0 < l) (dp : 0 < δ)
    (lo : ∀ u, l ≤ w u)
    (ineq : ∀ R ≥ 0, (∀ u, |f u| ≤ R*w u) → ∀ u, |f u| ≤ A + R*(w u - δ)) :
    ‖f‖ ≤ A/δ*‖w‖ := by
  refine Probe.weighted f (w := fun t => w (log t)) lp dp (fun _ _ => lo _)
    (fun _ _ => (le_abs_self _).trans (w.norm_coe_le_norm _)) ?_
  intro R r g t _
  exact ineq R r (fun u => by simpa using g _ (exp_pos u)) (log t)

lemma slopes {w : Test} {δ l γ : ℝ} (lp : 0 < l) (dp : 0 < δ)
    (lo : ∀ u, l ≤ w u) (loss : ∀ u, P.J w u ≤ w u - δ)
    (hg : γ ∈ Icc (0:ℝ) 1) (f : C1) :
    ‖f.slope‖ ≤ (‖P.system γ f‖ + P.mass*‖f.val‖)/δ*‖w‖ := by
  apply weighted _ _ lp dp lo
  intro R r g u
  have h : |(P.system γ f).slope u| ≤ ‖P.system γ f‖ :=
    ((P.system γ f).slope.norm_coe_le_norm _).trans (P.system γ f).slope_le
  rw [system_slope] at h
  refine (error hg h).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl ((P.slope_le _ _ g _).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (loss _) r)))

lemma values {W : Test} {δ γ a : ℝ} {I : Set ℝ} (dp : 0 < δ)
    (lo : ∀ u, 1 ≤ W u) (loss : ∀ u ∉ I, P.K W u ≤ W u - δ)
    (hg : γ ∈ Icc (0:ℝ) 1) (f : C1) (ha : 0 ≤ a) (small : ∀ u ∈ I, |f.val u| ≤ a) :
    ‖f.val‖ ≤ (‖(P.system γ f).val‖ + a)/min δ 1*‖W‖ := by
  apply weighted _ _ one_pos (lt_min dp one_pos) lo
  intro R r g u
  by_cases m : u ∈ I
  · exact (small u m).trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left (norm_nonneg _))
      (mul_nonneg r (sub_nonneg.mpr ((min_le_right _ _).trans (lo _)))))
  have h : |(P.system γ f).val u| ≤ ‖(P.system γ f).val‖ :=
    (P.system γ f).val.norm_coe_le_norm _
  rw [system_val] at h
  exact (error hg h).trans (add_le_add (le_add_of_nonneg_right ha)
    ((P.value_le _ _ g _).trans (mul_le_mul_of_nonneg_left
      ((loss u m).trans (sub_le_sub_left (min_le_left _ _) _)) r)))

end SparseLaw.Slope.LogInsert.Branch
