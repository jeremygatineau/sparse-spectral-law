module

public import SparseLaw.Slope.ForcingLimit

@[expose] public section


/-! # Convergence in value of the solutions for moving secants -/
open MeasureTheory Filter Topology Set Real
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Base
open Probe
variable (b : Base) {M δ : ℝ} {f k : C1}

private lemma norm_scale {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (a : ℝ) (x : X) :
    ‖a • x‖ = ‖a‖*‖x‖ := norm_smul a x

private lemma scale (h : 0 < M) (g : C1) : ‖M⁻¹ • g‖ = M⁻¹ * ‖g‖ := by
  rw [norm_scale (X := C1),Real.norm_of_nonneg (inv_pos.mpr h).le]

private lemma small (h : 0 < M) (w : ‖f‖ ≤ M) : ‖M⁻¹ • f‖ ≤ 1 := by
  rw [scale h,inv_mul_le_iff₀ h,mul_one]
  exact w

lemma track_residual {P : Probe b} (h : 1 ≤ M) (t : b.Tracks P δ)
    (wf : ‖f‖ ≤ M) (F : P.system 1 f = P.forcing)
    (K : b.probe.system 1 k = b.probe.forcing) :
    ‖(b.probe.system 1 (M⁻¹ • (f-k))).val‖ ≤ δ+δ := by
  have l := zero_lt_one.trans_le h
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro u
  have d := t.1.1 _ (small l wf) _ (exp_pos u)
  rw [← operator_val,← operator_val,map_smul,map_smul] at d
  change |M⁻¹*(P.operator f).val u - M⁻¹*(b.probe.operator f).val u| ≤ δ at d
  have j : |M⁻¹*(P.G u-b.probe.G u)| ≤ δ := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr l)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ h)).trans (t.2 u)
  have i : (P.system 1 f).val u = P.G u := by rw [F]; rfl
  rw [system_val,one_mul] at i
  have e : b.probe.system 1 (f-k) = b.probe.system 1 f - b.probe.system 1 k := by
    have sub {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : X →L[ℝ] X) (x y : X) : T (x-y) = T x-T y := map_sub _ _ _
    exact sub (X := C1) _ _ _
  rw [map_smul,e,K]
  change |M⁻¹*((b.probe.system 1 f).val u - b.probe.G u)| ≤ δ+δ
  rw [system_val,one_mul,show M⁻¹*(f.val u-(b.probe.operator f).val u-b.probe.G u) =
    M⁻¹*(P.G u-b.probe.G u)+(M⁻¹*(P.operator f).val u-M⁻¹*(b.probe.operator f).val u) by
      rw [← i]; ring]
  exact (abs_add_le _ _).trans (add_le_add j d)

theorem response_limit {ι : Type} {l : Filter ι} (P : ι → Probe b)
    (H : ∀ δ > 0, ∀ᶠ i in l, b.Tracks (P i) δ) :
    ∃ k : C1, b.probe.system 1 k = b.probe.forcing ∧
    ∃ g : ι → C1, (∀ᶠ i in l, (P i).system 1 (g i) = (P i).forcing) ∧
      Tendsto (fun i => (g i).val) l (𝓝 k.val) := by
  obtain ⟨r,p,C,c,U⟩ := b.nearby_inverse
  obtain ⟨k,⟨K,_⟩,_⟩ := U b.probe (b.at_base _ p.le) 1 ⟨zero_le_one,le_rfl⟩ b.probe.forcing
  let M := 1 + C*(2*b.d) + ‖k‖
  have h : 1 ≤ M := by unfold M; have := b.dp; linarith [mul_nonneg c.le b.dp.le,norm_nonneg k]
  have m := zero_lt_one.trans_le h
  have J (i) : ∃ g : C1, b.Near (P i) r →
      (P i).system 1 g = (P i).forcing ∧ ‖g‖ + ‖k‖ ≤ M := by
    by_cases t : b.Near (P i) r
    · obtain ⟨g,⟨G,w⟩,_⟩ := U _ t 1 ⟨zero_le_one,le_rfl⟩ (P i).forcing
      refine ⟨g,fun _ => ⟨G,add_le_add ?_ le_rfl⟩⟩
      exact w.trans ((mul_le_mul_of_nonneg_left (P i).forcing_bound c.le).trans (le_add_of_nonneg_left zero_le_one))
    exact ⟨0,fun e => (t e).elim⟩
  choose g D using J
  have T := H r p
  refine ⟨k,K,g,T.mono fun i t => (D i t.1).1,Metric.tendsto_nhds.mpr fun ε e => ?_⟩
  obtain ⟨δ,j,B⟩ := b.value_modulus (div_pos e m)
  filter_upwards [T,H (δ/2) (half_pos j)] with i t v
  obtain ⟨G,w⟩ := D i t.1
  have w' := small m ((norm_sub_le (g i) k).trans w)
  have wf : ‖g i‖ ≤ M := (le_add_of_nonneg_right (norm_nonneg k)).trans w
  have a := B _ w' ((b.track_residual h v wf G K).trans (by linarith))
  rw [dist_eq_norm]
  change ‖M⁻¹ • ((g i).val-k.val)‖ < ε/M at a
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr m).le,← div_eq_inv_mul] at a
  exact (div_lt_div_iff_of_pos_right m).mp a

end SparseLaw.Slope.LogInsert.Base
