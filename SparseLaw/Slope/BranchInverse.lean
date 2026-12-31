module

public import SparseLaw.Slope.BranchCompact
public import SparseLaw.Slope.BaseInverse

@[expose] public section


/-! # The signed inverse for operators near a reference law

The derivative bound uses a fixed weight and a fixed positive margin.
Small changes in the leading action on that one weight suffice.
-/
open MeasureTheory Set Filter Topology Real
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Branch
variable {Ω : Type} [MeasurableSpace Ω] (P : Branch Ω)

structure Loss where
  w : Test
  l : ℝ
  δ : ℝ
  lp : 0 < l
  dp : 0 < δ
  lo : ∀ u, l ≤ w u
  loss : ∀ u, P.J w u ≤ w u - δ

variable {Ξ : Type} [MeasurableSpace Ξ]

def Near (A : P.Loss) (Q : Branch Ξ) (M η : ℝ) : Prop :=
  Q.mass ≤ M ∧ (∀ u, Q.J A.w u ≤ A.w u - A.δ/2) ∧
  ∀ f : C1, ‖f‖ ≤ 1 → ∀ u, |Q.L f.val u - P.L f.val u| ≤ η

lemma residual (A : P.Loss) {Q : Branch Ξ} {M η γ : ℝ} (h : P.Near A Q M η)
    (hg : γ ∈ Icc (0:ℝ) 1) {f : C1} (hf : ‖f‖ ≤ 1) :
    ‖(P.system γ f).val‖ ≤ ‖Q.system γ f‖ + η := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro u
  have p : |(Q.system γ f).val u| ≤ ‖Q.system γ f‖ :=
    ((Q.system γ f).val.norm_coe_le_norm _).trans (Q.system γ f).val_le
  have j : |γ*(Q.L f.val u - P.L f.val u)| ≤ η := by
    rw [abs_mul,abs_of_nonneg hg.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hg.2).trans (h.2.2 f hf u)
  rw [Real.norm_eq_abs,system_val,show f.val u - γ * P.L f.val u =
    (Q.system γ f).val u + γ*(Q.L f.val u - P.L f.val u) by rw [system_val]; ring]
  exact (abs_add_le _ _).trans (add_le_add p j)

private lemma unit_lower (D : P.Drift) (T : P.Trivial) (A : P.Loss) (M : ℝ) :
    ∃ η > (0:ℝ), ∀ (Q : Branch Ξ), P.Near A Q M η → ∀ γ ∈ Icc (0:ℝ) 1,
      ∀ f : C1, ‖f‖ = 1 → η < ‖Q.system γ f‖ := by
  have l : Tendsto (fun t : ℝ => (t + M*t)/(A.δ/2)*‖A.w‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun t : ℝ => (t + M*t)/(A.δ/2)*‖A.w‖) 0 by
      fun_prop).continuousWithinAt (s := Ioi 0) |>.tendsto
  obtain ⟨ε,(e : 0 < ε),s,a⟩ := (eventually_mem_nhdsWithin.and
    (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).eventually (gt_mem_nhds one_pos)).and
        (l.eventually (gt_mem_nhds one_pos)))).exists
  obtain ⟨δ,p,H⟩ := P.modulus D T e
  refine ⟨min ε (δ/2),lt_min e (half_pos p),fun Q h γ hg f unit => ?_⟩
  by_contra! bad
  have v := H _ hg f unit.le ((P.residual A h hg unit.le).trans (by
    linarith only [bad,min_le_right ε (δ/2)]))
  have w := Q.slopes A.lp (half_pos A.dp) A.lo h.2.1 hg f
  have j : ‖f.slope‖ < 1 := by
    refine w.trans_lt (lt_of_le_of_lt ?_ a)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (add_le_add (bad.trans (min_le_left _ _))
        (mul_le_mul h.1 v.le (norm_nonneg _) (Q.mass_nn.trans h.1)))
      (half_pos A.dp).le) (norm_nonneg _)
  exact (show ‖f‖ < 1 from max_lt (v.trans s) j).ne unit

private lemma scale_norm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a : ℝ) (x : X) : ‖a • x‖ = ‖a‖*‖x‖ := norm_smul a x

theorem nearby_lower (D : P.Drift) (T : P.Trivial) (A : P.Loss) (M : ℝ) :
    ∃ η > (0:ℝ), ∀ (Q : Branch Ξ), P.Near A Q M η → ∀ γ ∈ Icc (0:ℝ) 1,
      ∀ f : C1, ‖f‖ ≤ η⁻¹*‖Q.system γ f‖ := by
  obtain ⟨η,p,h⟩ := P.unit_lower (Ξ := Ξ) D T A M
  refine ⟨η,p,fun Q a γ g f => ?_⟩
  rcases (norm_nonneg f).eq_or_lt with z|fp
  · exact z.ge.trans (mul_nonneg (inv_pos.mpr p).le (norm_nonneg (Q.system γ f)))
  have b := h Q a γ g (‖f‖⁻¹ • f) (by
    rw [scale_norm (X := C1),Real.norm_of_nonneg (inv_pos.mpr fp).le,inv_mul_cancel₀ fp.ne'])
  rw [map_smul,scale_norm (X := C1),Real.norm_of_nonneg (inv_pos.mpr fp).le,
    ← div_eq_inv_mul,lt_div_iff₀ fp] at b
  rw [← div_eq_inv_mul,le_div_iff₀ p,mul_comm]
  exact b.le

theorem nearby_inverse (D : P.Drift) (T : P.Trivial) (A : P.Loss) (M : ℝ) :
    ∃ η > (0:ℝ), ∀ (Q : Branch Ξ), P.Near A Q M η → ∀ γ ∈ Icc (0:ℝ) 1,
      ∀ y : C1, ∃! f : C1, Q.system γ f = y ∧ ‖f‖ ≤ η⁻¹*‖y‖ := by
  obtain ⟨η,p,h⟩ := P.nearby_lower (Ξ := Ξ) D T A M
  refine ⟨η,p,fun Q a => ?_⟩
  exact Base.invert (X := C1) Q.operator (fun γ f => Q.system γ f) (fun _ _ => rfl)
    (inv_pos.mpr p) (h Q a)

theorem inverse (D : P.Drift) (T : P.Trivial) (A : P.Loss) :
    ∃ C > (0:ℝ), ∀ γ ∈ Icc (0:ℝ) 1,
      ∀ y : C1, ∃! f : C1, P.system γ f = y ∧ ‖f‖ ≤ C*‖y‖ := by
  obtain ⟨η,p,h⟩ := P.nearby_inverse (Ξ := Ω) D T A P.mass
  exact ⟨_,inv_pos.mpr p,h P ⟨le_rfl, fun u => (A.loss u).trans
    (sub_le_sub_left (half_lt_self A.dp).le _),by simp [p.le]⟩⟩

end SparseLaw.Slope.LogInsert.Branch
