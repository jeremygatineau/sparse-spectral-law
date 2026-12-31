module

public import SparseLaw.Slope.LogBound

@[expose] public section


/-! # Invertibility on bounded C¹ tests at every interior stationary law

If the common lower bound failed, take unit vectors with vanishing
residual. A local uniform limit solves the signed homogeneous equation,
so vanishes. Drift then controls all values. The estimate with the
squared coefficients gives convergence of the derivatives as well.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert
open Probe
namespace Base

variable (b : Base)

private lemma scale_norm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a : ℝ) (x : X) : ‖a • x‖ = ‖a‖*‖x‖ := norm_smul a x

lemma invert {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T : X →L[ℝ] X) (S : ℝ → X → X) (e : ∀ γ x, S γ x = x - γ • T x)
    {C : ℝ} (hc : 0 < C) (h : ∀ γ ∈ Icc (0:ℝ) 1, ∀ x, ‖x‖ ≤ C*‖S γ x‖) :
    ∀ γ ∈ Icc (0:ℝ) 1, ∀ y : X, ∃! x, S γ x = y ∧ ‖x‖ ≤ C*‖y‖ := by
  simp only [e] at h ⊢
  exact continuation (ContinuousLinearMap.id ℝ X) T hc (fun y => ⟨y,rfl⟩) h

/-- The two comparisons used below only require uniform control on
values. Perturbations are not measured in the C¹ operator norm. -/
def Near (B : Probe b) (δ : ℝ) : Prop :=
  (∀ f : C1, ‖f‖ ≤ 1 → ∀ t > 0, |B.L f.val t - b.probe.L f.val t| ≤ δ) ∧
  (∀ t > 0, |(∫ z, B.J t z ∂B.pair) - ∫ z, b.J t z ∂b.pair| ≤ δ) ∧
  (∀ M ≥ 0, ∀ t > 0, |B.KW M t - b.KW M t| ≤ (1+M)*δ)

lemma at_base (δ : ℝ) (h : 0 ≤ δ) : b.Near b.probe δ := by
  refine ⟨by simp [h],fun t _ => ?_,fun M m t _ => ?_⟩
  · change |(∫ z, b.J t z ∂b.pair) - ∫ z, b.J t z ∂b.pair| ≤ δ
    simpa
  · change |b.KW M t - b.KW M t| ≤ _
    rw [sub_self,abs_zero]
    positivity

def radius (n : ℕ) : ℝ := 1/((n:ℝ)+1)

private lemma approximate_failure
    (bad : ∀ δ > (0:ℝ), ∀ C > (0:ℝ), ∃ B, b.Near B δ ∧
      ∃ γ ∈ Icc (0:ℝ) 1, ∃ f : C1, C*‖B.system γ f‖ < ‖f‖) :
    ∃ (B : ℕ → Probe b) (γ : ℕ → ℝ) (f : ℕ → C1),
      (∀ n, b.Near (B n) (radius n)) ∧ (∀ n, γ n ∈ Icc (0:ℝ) 1) ∧ (∀ n, ‖f n‖ = 1) ∧
      Tendsto (fun n => ‖(B n).system (γ n) (f n)‖) atTop (𝓝 0) := by
  have h (n : ℕ) : ∃ B, b.Near B (radius n) ∧ ∃ γ ∈ Icc (0:ℝ) 1,
      ∃ f : C1, ‖f‖ = 1 ∧ ‖B.system γ f‖ ≤ radius n := by
    have p : 0 < (n:ℝ)+1 := by positivity
    obtain ⟨B,hB,γ,g,f,e⟩ := bad _ (show 0 < radius n by unfold radius; positivity) _ p
    have fp := (mul_nonneg p.le (norm_nonneg (B.system γ f))).trans_lt e
    refine ⟨B,hB,γ,g,‖f‖⁻¹ • f,?_,?_⟩
    · rw [scale_norm (X := C1),Real.norm_of_nonneg (inv_pos.mpr fp).le,inv_mul_cancel₀ fp.ne']
    · rw [radius,map_smul,scale_norm (X := C1),Real.norm_of_nonneg (inv_pos.mpr fp).le,
        ← div_eq_inv_mul,div_le_div_iff₀ fp p]
      linarith only [e]
  choose B H γ g f p e using h
  exact ⟨B,γ,f,H,g,p,squeeze_zero (fun n => norm_nonneg ((B n).system (γ n) (f n))) e
    tendsto_one_div_add_atTop_nhds_zero_nat⟩

private lemma limit_zero {γ : ℕ → ℝ} {g : ℝ} {f : ℕ → C1} {k : Test}
    (hg : g ∈ Icc (0:ℝ) 1) (G : Tendsto γ atTop (𝓝 g))
    (unit : ∀ n, ‖f n‖ ≤ 1)
    (L : Tendsto (fun n => ‖(b.probe.system (γ n) (f n)).val‖) atTop (𝓝 0))
    (U : ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun n => (f n).val) k atTop K) :
    k = 0 := by
  have c (x : ℝ) : Tendsto (fun n => (f n).val x) atTop (𝓝 (k x)) :=
    (U {x} isCompact_singleton).tendsto_at (mem_singleton x)
  apply b.signed hg
  intro t ht
  have l : Tendsto (fun n => (b.probe.operator (f n)).val (log t)) atTop (𝓝 (b.L true k t)) := by
    have k0 : b.L true k t = b.probe.L k t := by
      rw [Probe.L_eq]
      apply integral_congr_ae
      refine .of_forall fun z => ?_
      simp only [Probe.test,Probe.c,Probe.r,Probe.x,Probe.y,Probe.plus,Probe.minus,
        probe,Probe.d,plus,minus,factor,↓reduceIte]
      ring
    rw [k0]
    simp_rw [operator_val,exp_log ht,Probe.L_eq]
    refine tendsto_integral_of_dominated_convergence (fun _ => (b.d:ℝ))
      (fun n => (b.probe.mtest _ _).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [b.nn] with z hz
      apply (b.probe.test_bound _ ht hz).trans
      exact mul_le_of_le_one_right b.dp.le ((f n).val_le.trans (unit n))
    · exact .of_forall fun z => (( (c (b.probe.x t z)).const_mul (b.probe.c t z)).sub
        ((c (b.probe.y t z)).const_mul (b.probe.r t z))).const_mul (b.d:ℝ)
  have v : Tendsto (fun n => (b.probe.system (γ n) (f n)).val (log t)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (b.probe.system (γ n) (f n)).val.norm_coe_le_norm _) L
  simp only [system_val] at v
  exact sub_eq_zero.mp (tendsto_nhds_unique ((c _).sub (G.mul l)) v)

private lemma local_to_global {γ : ℕ → ℝ} {f : ℕ → C1}
    (hg : ∀ n, γ n ∈ Icc (0:ℝ) 1)
    (L : Tendsto (fun n => ‖(b.probe.system (γ n) (f n)).val‖) atTop (𝓝 0))
    (U : ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun n => (f n).val) (fun _ => 0) atTop K) :
    Tendsto (fun n => ‖(f n).val‖) atTop (𝓝 0) := by
  obtain ⟨M,m,θ,hθ,l,hl,u,_,F⟩ := b.drift
  let K := log '' Icc l u
  have sub : Icc l u ⊆ ({0} : Set ℝ)ᶜ := fun _ h => (hl.trans_le h.1).ne'
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn (continuousOn_log.mono sub)
  let C := (1+M)/(1-θ)
  have h := b.probe.value_estimate m hθ (l := l) (u := u) F
  have v : Tendsto (fun n => ‖(f n).val‖) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun ε e => .of_forall fun _ => e.trans_le (norm_nonneg _),?_⟩
    intro ε e
    have Z : Tendsto (fun x : ℝ => (x+x)*C) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show ContinuousAt (fun x : ℝ => (x+x)*C) 0 by fun_prop).continuousWithinAt
        (s := Ioi 0) |>.tendsto
    obtain ⟨δ,(dp : 0 < δ),small⟩ := (eventually_mem_nhdsWithin.and
      (Z.eventually (gt_mem_nhds e))).exists
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (U K hK) δ dp,
      L.eventually (gt_mem_nhds dp)] with n hn l
    have bound := h _ (hg n) (f n) δ dp.le (fun x hx => by
      simpa [Real.dist_eq] using (hn x hx).le)
    rcases le_total 0 C with c|c
    · exact bound.trans_lt ((mul_le_mul_of_nonneg_right (add_le_add l.le le_rfl) c).trans_lt small)
    · exact bound.trans_lt ((mul_nonpos_of_nonneg_of_nonpos
        (add_nonneg (norm_nonneg (b.probe.system (γ n) (f n)).val) dp.le) c).trans_lt e)
  exact v

/-- Small residual in value alone forces small values on any bounded
C¹ ball. The derivatives need not tend to zero. -/
theorem value_modulus {ε : ℝ} (e : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ f : C1, ‖f‖ ≤ 1 → ‖(b.probe.system 1 f).val‖ ≤ δ → ‖f.val‖ < ε := by
  by_contra! bad
  choose f h using fun n => bad (radius n) (by unfold radius; positivity)
  have L : Tendsto (fun n => ‖(b.probe.system 1 (f n)).val‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun n => (h n).2.1) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k,ψ,hψ,_,U⟩ := C1.subseq (f := f) (fun n => (h n).1)
  have m := b.limit_zero (f := f ∘ ψ) (γ := fun _ => 1) ⟨zero_le_one,le_rfl⟩ tendsto_const_nhds
    (fun n => (h _).1) (L.comp hψ.tendsto_atTop) U
  subst k
  have V := b.local_to_global (f := f ∘ ψ) (γ := fun _ => 1)
    (fun _ => ⟨zero_le_one,le_rfl⟩) (L.comp hψ.tendsto_atTop) U
  obtain ⟨n,j⟩ := (V.eventually (gt_mem_nhds e)).exists
  exact ((h (ψ n)).2.2).not_gt j

private lemma residual {B : Probe b} {δ γ : ℝ} (c : b.Near B δ)
    (hg : γ ∈ Icc (0:ℝ) 1) {f : C1} (hf : ‖f‖ ≤ 1) :
    ‖(b.probe.system γ f).val‖ ≤ ‖B.system γ f‖ + δ := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro u
  have p : |(B.system γ f).val u| ≤ ‖B.system γ f‖ :=
    ((B.system γ f).val.norm_coe_le_norm _).trans (B.system γ f).val_le
  have z := c.1 f hf _ (exp_pos u)
  have j : |γ*(B.L f.val (exp u) - b.probe.L f.val (exp u))| ≤ δ := by
    rw [abs_mul,abs_of_nonneg hg.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hg.2).trans z
  rw [system_val,operator_val] at p
  rw [Real.norm_eq_abs,system_val,operator_val]
  obtain ⟨i,k⟩ := abs_le.mp p
  obtain ⟨l,r⟩ := abs_le.mp j
  apply abs_le.mpr
  constructor <;> linarith only [i,k,l,r]

private lemma close_slope :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ B, b.Near B (radius n) → ∀ γ ∈ Icc (0:ℝ) 1, ∀ f : C1,
      ‖f.slope‖ ≤ (‖B.system γ f‖ + b.d*‖f.val‖)*C := by
  obtain ⟨M,m,e,p,δ,dp,H⟩ := b.uniform_loss
  have L : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have S : Tendsto (fun n => radius n + e*((1+M)*radius n)) atTop (𝓝 0) := by
    simpa using L.add ((L.const_mul (1+M)).const_mul e)
  refine ⟨(b.d+e*(1+M))/(δ/2),?_⟩
  filter_upwards [S.eventually (gt_mem_nhds (half_pos dp))] with n h B c
  apply B.slope_estimate m p (half_pos dp)
  intro t ht
  linarith only [H t ht,h,(abs_le.mp (c.2.1 t ht)).2,
    mul_le_mul_of_nonneg_left (abs_le.mp (c.2.2 M m.le t ht)).2 p.le]

theorem nearby_lower : ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∀ B, b.Near B δ →
    ∀ γ ∈ Icc (0:ℝ) 1, ∀ f : C1, ‖f‖ ≤ C*‖B.system γ f‖ := by
  by_contra! bad
  obtain ⟨B,γ,f,H,hγ,hf,L⟩ := b.approximate_failure bad
  have R0 : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have Z : Tendsto (fun n => ‖(b.probe.system (γ n) (f n)).val‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => b.residual (H n) (hγ n) (hf n).le) ?_
    simpa using L.add R0
  obtain ⟨g,hg,φ,hφ,G⟩ := isCompact_Icc.tendsto_subseq hγ
  obtain ⟨k,ψ,hψ,_,U⟩ := C1.subseq (f := f ∘ φ) (fun n => (hf _).le)
  let r := φ ∘ ψ
  have R := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have m := b.limit_zero (f := f ∘ r) (γ := γ ∘ r) hg (G.comp hψ.tendsto_atTop)
    (fun _ => (hf _).le) (Z.comp R) U
  subst k
  have v := b.local_to_global (f := f ∘ r) (γ := γ ∘ r) (fun _ => hγ _) (Z.comp R) U
  obtain ⟨D,dh⟩ := b.close_slope
  have d : Tendsto (fun n => ‖(f (r n)).slope‖) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => norm_nonneg _)
      ((R.eventually dh).mono fun n e => e _ (H _) _ (hγ (r n)) (f _)) ?_
    simpa [r] using ((L.comp R).add (v.const_mul (b.d:ℝ))).mul_const D
  have c : Tendsto (fun n => max ‖(f (r n)).val‖ ‖(f (r n)).slope‖) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n => (hf (r n)).symm
  exact one_ne_zero (tendsto_nhds_unique c (by simpa only [max_self, Function.comp_apply] using v.max d))

lemma system_apply (B : Probe b) (γ : ℝ) (f : C1) : B.system γ f = f - γ • B.operator f := rfl

theorem nearby_inverse : ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∀ B, b.Near B δ →
    ∀ γ ∈ Icc (0:ℝ) 1, ∀ y : C1, ∃! x : C1, B.system γ x = y ∧ ‖x‖ ≤ C*‖y‖ := by
  obtain ⟨δ,p,C,hc,h⟩ := b.nearby_lower
  refine ⟨δ,p,C,hc,fun B H => ?_⟩
  let S : ℝ → C1 → C1 := fun γ x => B.system γ x
  have e : ∀ γ x, S γ x = x - γ • B.operator x := b.system_apply B
  exact invert (X := C1) B.operator S e hc (h B H)

theorem inverse : ∃ C > (0:ℝ), ∀ γ ∈ Icc (0:ℝ) 1, ∀ y : C1,
    ∃! x : C1, b.probe.system γ x = y ∧ ‖x‖ ≤ C*‖y‖ := by
  obtain ⟨δ,p,C,hc,h⟩ := b.nearby_inverse
  exact ⟨C,hc,h _ (b.at_base _ p.le)⟩

end Base
end SparseLaw.Slope.LogInsert
