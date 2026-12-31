module

public import SparseLaw.Edge.Monotone
public import SparseLaw.Edge.Rates
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! The cubic balance, for every realization of the stationary laws.

The mean m and the radial function of a stationary law are the numbers `mean d q η` and
`regularized d q η`, so the statements with rates of `Edge/Rates` apply to every `Family` and
`Model`. Here we draw the qualitative conclusions.

* `joint_limits`: (η + (1-q) m)/m³ → c = 1/(1-1/d) and (1 - F_η(q))/m² → 1, as q → 1 and η → 0 with no
  relation between the two rates.
* `tail_slope`: if η is much smaller than h = 1 - q, the first limit reads h ≈ c m². So
  (1 - F_η(1-h))/h → 1/c. For the limit F this gives the slope 1/c by monotonicity.
* `mean_window`: at q = 1 + u ε², η = ε³ the ratio m/ε tends to the positive root of c f³ + u f = 1.
* `regularized_exterior`: 1 - F_η(q) ≤ (m + η)²/q → 0 for q ≥ 1.

`cubic_balance` collects these statements for a model. -/
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace SparseLaw

namespace Stationary
open PoissonMoments PoissonLaw AmplitudeEdge

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d : ℝ≥0} {q η : ℝ}

/-- The joint cubic law. No relation between 1 - q and η is assumed. -/
theorem joint_limits (hd : 1 < (d:ℝ)) :
    let L := (𝓝 (1 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))
    Tendsto (fun z : ℝ × ℝ => (z.2 + (1 - z.1) * mean d z.1 z.2) /
      (mean d z.1 z.2)^3) L (𝓝 (1 / (1 - 1 / (d:ℝ)))) ∧
    Tendsto (fun z : ℝ × ℝ => (1 - regularized d z.1 z.2) /
      (mean d z.1 z.2)^2) L (𝓝 1) :=
  ⟨by simpa using ((cubic_balance_rate hd).1.trans_tendsto scale_zero).add_const (1 / (1 - 1/(d:ℝ))),
    by simpa using ((cubic_balance_rate hd).2.trans_tendsto scale_zero).add_const 1⟩

lemma edge_coefficient_pos (hd : 1 < (d:ℝ)) : 0 < 1 / (1 - 1/(d:ℝ)) :=
  one_div_pos.mpr (sub_pos.mpr ((div_lt_one (by linarith)).mpr hd))

/-- **The slope on the inner side of the edge.** Let η ≤ h² for h = 1 - q. The cubic balance (η + h m)/m³ → c gives
(η/m³)² ≤ h ((η + h m)/m³)³ → 0, hence h/m² → c. With (1 - F_η)/m² → 1 the slope is 1/c. -/
theorem tail_slope (hd : 1 < (d:ℝ)) :
    ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ),
      |(1 - regularized d (1-h) η) / h - (1 - 1/(d:ℝ))| < ε := by
  let L := (𝓝[>] (0:ℝ)).curry (𝓝[>] (0:ℝ))
  have h0 : Tendsto Prod.fst L (𝓝 (0:ℝ)) :=
    (tendsto_fst.mono_left curry_le_prod).mono_right nhdsWithin_le_nhds
  have T : Tendsto (fun x : ℝ × ℝ => (1 - x.1, x.2)) L edge :=
    (by simpa using h0.const_sub 1 : Tendsto (fun x : ℝ × ℝ => 1 - x.1) L (𝓝 1)).prodMk
      (tendsto_snd.mono_left curry_le_prod)
  let m := fun x : ℝ × ℝ => mean d (1 - x.1) x.2
  have pos : ∀ᶠ x : ℝ × ℝ in L, 0 < x.1 ∧ 0 < x.2 ∧ x.2 ≤ x.1^2 ∧ 0 < m x := by
    have small : ∀ᶠ x : ℝ × ℝ in L, 0 < x.1 ∧ x.2 ≤ x.1^2 := eventually_curry_iff.mpr <| by
      filter_upwards [self_mem_nhdsWithin] with h hh
      filter_upwards [(nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0) (Iio_mem_nhds (pow_pos hh 2))] with η hη
        using ⟨hh, hη.le⟩
    filter_upwards [small, T.eventually edge_pos] with x p h
    exact ⟨p.1, h.2, p.2, mean_pos (z := (1 - x.1, x.2)) h (by linarith)⟩
  have balance : Tendsto (fun x => (x.2 + x.1 * m x) / m x^3) L (𝓝 (1 / (1 - 1/(d:ℝ)))) := by
    simpa [Function.comp_def] using (joint_limits hd).1.comp T
  have tail : Tendsto (fun x => (1 - regularized d (1 - x.1) x.2) / m x^2) L (𝓝 1) := by
    simpa [Function.comp_def] using (joint_limits hd).2.comp T
  clear_value m
  have small : Tendsto (fun x => x.2 / m x^3) L (𝓝 0) := by
    have lim : Tendsto (fun x => √(x.1 * ((x.2 + x.1 * m x) / m x^3)^3)) L (𝓝 0) := by
      simpa using (h0.mul (balance.pow 3)).sqrt
    refine squeeze_zero' ?_ ?_ lim <;> filter_upwards [pos] with x ⟨h, η, le, r⟩
    · positivity
    refine Real.le_sqrt_of_sq_le ?_
    calc (x.2 / m x^3)^2 ≤ (x.1^2 / m x^3)^2 := by gcongr
      _ = x.1 * (x.1 * m x / m x^3)^3 := by field_simp
      _ ≤ _ := by gcongr; linarith
  have lim := tail.div (balance.sub small) (by simpa using (edge_coefficient_pos hd).ne')
  rw [sub_zero, one_div_one_div] at lim
  have lim := lim.congr' (f₂ := fun x => (1 - regularized d (1 - x.1) x.2) / x.1) (pos.mono fun x ⟨h, _, _, r⟩ => by
    simp only [Pi.div_apply, ← sub_div, add_sub_cancel_left]; field_simp)
  intro ε hε
  simpa only [L, Real.dist_eq, eventually_curry_iff] using Metric.tendsto_nhds.mp lim ε hε

/-- The window at drift u, for any root f of the cubic. -/
lemma window_limit (hd : 1 < (d:ℝ)) {u f : ℝ} (hf : 0 < f)
    (cub : 1 / (1 - 1/(d:ℝ)) * f^3 + u * f = 1) :
    Tendsto (fun ε => mean d (1 + u * ε^2) (ε^3) / ε) (𝓝[>] 0) (𝓝 f) := by
  obtain ⟨C, ρ, ρ0, H⟩ := window_rate hd |u|
  have e0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ (by simpa using (e0.pow 2).const_mul C))
  filter_upwards [Ioo_mem_nhdsGT ρ0] with ε hε using H u ε f le_rfl hε.1 hε.2 hf cub

/-- The window for the canonical mean at every drift. -/
theorem mean_window {d : ℝ≥0} (hd : 1 < (d : ℝ)) :
    ∀ u : ℝ, ∃ f : ℝ, (0 < f ∧ 1 / (1 - 1 / (d : ℝ)) * f^3 + u * f = 1) ∧
      Tendsto (fun ε => mean d (1 + u * ε^2) (ε^3) / ε) (𝓝[>] 0) (𝓝 f) := fun u =>
  let ⟨f, hf, _⟩ := Window.positive_root (edge_coefficient_pos hd) u
  ⟨f, hf, window_limit hd hf.1 hf.2⟩

/-- The exterior limit includes the edge itself. -/
theorem regularized_exterior (hd : 1 < (d:ℝ)) (hq : 1 ≤ q) :
    Tendsto (regularized d q) (𝓝[>] 0) (𝓝 1) := by
  have dp : 0 < (d:ℝ) := by linarith
  have q0 : 0 < q := by linarith
  obtain ⟨P⟩ := Tree.family dp
  have pos : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η := self_mem_nhdsWithin
  have e0 : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have b0 : Tendsto (fun η => (mean d q η + η)^2) (𝓝[>] 0) (𝓝 0) := by
    rcases hq.eq_or_lt with rfl | h
    · obtain ⟨C, -, H⟩ := edge_scales hd
      have T : Tendsto (fun η : ℝ => ((1:ℝ), η)) (𝓝[>] 0) edge := tendsto_const_nhds.prodMk tendsto_id
      exact squeeze_zero' (.of_forall fun _ => sq_nonneg _) ((T.eventually H).mono fun _ h => h.1)
        (by simpa using (scale_zero.comp T).const_mul C)
    · refine squeeze_zero' (.of_forall fun _ => sq_nonneg _) ?_
        (by simpa using (e0.const_mul ((q-1)⁻¹ + 1)).pow 2)
      filter_upwards [pos] with η he
      have L := P.law q η q0 he
      have a := L.mean_le dp q0 he
      have b := L.mean_pos q0 he
      rw [show (∫ i, (P.inputs q η).X q i ∂_) = mean d q η from P.mean_eq dp q0 he] at a b
      have : mean d q η ≤ (q-1)⁻¹ * η := by
        rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have R : ∀ᶠ η in 𝓝[>] 0, 1 - regularized d q η ∈ Set.Icc 0 ((mean d q η + η)^2 / q) := by
    filter_upwards [pos] with η he
    rw [← P.regularized_eq dp q0 he, ← P.mean_eq dp q0 he, Family.regularized, sub_sub_cancel]
    exact (P.law q η q0 he).radial dp q0 he
  have lim := squeeze_zero' (R.mono fun _ h => h.1) (R.mono fun _ h => h.2)
    (by simpa using b0.div_const q)
  simpa using lim.const_sub 1

/-- The slope of the unregularized tail. The bound at the continuity points of F extends to all radii
by monotonicity. -/
private lemma Model.slope (P : Model μ d) (hd : 1 < (d:ℝ)) :
    Tendsto (fun h => (1 - P.F (1 - h)) / h) (𝓝[>] 0) (𝓝 (1 - 1/(d:ℝ))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, H⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset zero_lt_one).mp
    (tail_slope hd (ε/2) (half_pos hε))
  let M := fun x => 1 - P.F (1 - x)
  have mono : Monotone M := fun _ _ h => sub_le_sub_left (P.mono (sub_le_sub_left h 1)) 1
  have quotient {x : ℝ} (hx : 0 < x) :
      |M x / x - (1 - 1/(d:ℝ))| = |M x - (1 - 1/(d:ℝ)) * x| / x := by
    rw [show M x / x - (1 - 1/(d:ℝ)) = (M x - (1 - 1/(d:ℝ)) * x) / x by field_simp, abs_div,
      abs_of_pos hx]
  have bound : ∀ x ∈ Set.Ioo 0 δ, ContinuousAt M x → |M x - (1 - 1/(d:ℝ)) * x| ≤ ε/2 * x := by
    intro x hx cx
    have q0 : 0 < 1 - x := by linarith [hx.2, hδ.2]
    have cF : ContinuousAt P.F (1 - x) := by
      have c := (cx.comp_of_eq (f := fun y => 1 - y) (x := 1 - x) (by fun_prop)
        (sub_sub_cancel 1 x)).const_sub 1
      simpa [ContinuousAt, M, Function.comp_def] using c
    rw [← div_le_iff₀ hx.1, ← quotient hx.1]
    refine le_of_tendsto ((((P.convergence _ q0 cF).const_sub 1).div_const x).sub_const _).abs ?_
    filter_upwards [H hx, self_mem_nhdsWithin] with η h he
    have h := h.le
    rwa [← P.regularized_eq (by linarith) q0 he] at h
  filter_upwards [Ioo_mem_nhdsGT hδ.1] with x hx
  rw [Real.dist_eq, quotient hx.1]
  exact ((div_le_iff₀ hx.1).mpr (Curvature.extend_bound mono (P := fun x => (1 - 1/(d:ℝ)) * x)
    (R := fun x => ε/2 * x) (by fun_prop) (by fun_prop) bound hx)).trans_lt (half_lt_self hε)

/-- The joint limits, the slope of the unregularized tail, and the window. In the window ε is
the positive cube root of η, avoiding fractional powers. -/
theorem cubic_balance (P : Model μ d) (hd : 1 < (d : ℝ)) :
    let c := 1 / (1 - 1 / (d : ℝ))
    let L := (𝓝 (1 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))
    Tendsto (fun z : ℝ × ℝ => (z.2 + (1 - z.1) * P.mean z.1 z.2) /
      (P.mean z.1 z.2)^3) L (𝓝 c) ∧
    Tendsto (fun z : ℝ × ℝ => (1 - P.regularized z.1 z.2) /
      (P.mean z.1 z.2)^2) L (𝓝 1) ∧
    Tendsto (fun h => (1 - P.F (1 - h)) / h) (𝓝[>] 0) (𝓝 (1 / c)) ∧
    ∀ u : ℝ, ∃ f : ℝ, (0 < f ∧ c * f^3 + u * f = 1) ∧
      (∀ g : ℝ, 0 < g ∧ c * g^3 + u * g = 1 → g = f) ∧
      Tendsto (fun ε => P.mean (1 + u * ε^2) (ε^3) / ε) (𝓝[>] 0) (𝓝 f) := by
  intro c L
  have dp : 0 < (d:ℝ) := by linarith
  have J := joint_limits hd
  refine ⟨J.1.congr' ?_, J.2.congr' ?_, by simpa only [c, one_div_one_div] using P.slope hd,
    fun u => ?_⟩
  · filter_upwards [edge_pos] with z h
    rw [P.mean_eq dp h.1 h.2]
  · filter_upwards [edge_pos] with z h
    rw [P.mean_eq dp h.1 h.2, P.regularized_eq dp h.1 h.2]
  · obtain ⟨f, hf, uniq⟩ := Window.positive_root (edge_coefficient_pos hd) u
    refine ⟨f, hf, uniq, (window_limit hd hf.1 hf.2).congr' ?_⟩
    have e0 : Tendsto (fun ε : ℝ => 1 + u * ε^2) (𝓝[>] 0) (𝓝 (1 + u * 0^2)) :=
      ((by fun_prop : Continuous fun ε : ℝ => 1 + u * ε^2).tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [e0.eventually_const_lt (by simp : (0:ℝ) < 1 + u * 0^2), self_mem_nhdsWithin]
      with ε hq he
    rw [P.mean_eq dp hq (pow_pos he 3)]

end Stationary
end SparseLaw
