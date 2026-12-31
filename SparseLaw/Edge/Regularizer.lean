module

public import SparseLaw.Edge.FibreLimits
public import SparseLaw.Edge.Scaling

@[expose] public section


/-! Removal of the regularizer.

At a fixed q = 1 - h with small h ≥ 0 the normalized messages X/m converge as η → 0, in every L^p and
at the rate of the shift τ = η/m. Indeed two such messages differ by O(τ + τ') by `Sol.lipschitz_q`,
and τ ≤ C η^(2/3) for q ≤ 1. The limits form the unregularized solution curve h ↦ (δ h, Y h), which
satisfies Y = S Y/(1 - h + δ SY S'Y) (`exists_curve`). The spectral law is not used.

The general statement `Sol.exists_limit` holds for solutions along any fibred filter on which q is
constant along the fibres and the shift vanishes. -/
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped NNReal
noncomputable section
namespace SparseLaw.AmplitudeEdge
open PoissonMoments Stationary Stationary.Tree

variable {d : ℝ≥0}

section limit
variable {I K : Type*} {l : Filter (I × K)} {l₀ : Filter I} {n : I → Filter K}
  {q δ : I → ℝ} {D τ : I × K → ℝ} {y : I × K → Env → ℝ} {Y : I → Env → ℝ}

private lemma limit_equation (hd : 1 < (d:ℝ)) (F : Fibered l l₀ n τ)
    (S : Sol d l (fun x => q x.1) D τ y) (mY : ∀ i, Measurable (Y i))
    (TY : Tame d l (fun x => Y x.1) (fun _ => 1))
    (hY : Tame d l (fun x w => Y x.1 w - y x w) τ) (hδ : (fun x => δ x.1 - D x) =O[l] τ) :
    ∀ᶠ i in l₀, Equation d (q i) (δ i) 0 (Y i) := by
  have dp : 0 < (d:ℝ) := by linarith
  let R := fun i w => q i * Y i w - ((0 + side d true (Y i) w) -
    δ i * ((0 + side d true (Y i) w) * ((0 + side d false (Y i) w) * Y i w)))
  have mR (i) : Measurable (R i) := by
    have := measurable_side (d := d) (b := true) (mY i)
    have := measurable_side (d := d) (b := false) (mY i)
    have := mY i
    fun_prop
  have dA (b) : Tame d l (fun x w => side d b (Y x.1) w - arm d b τ y x w) τ :=
    ((hY.side dp b).sub (Tame.const (isBigO_refl τ l))).congr
      (fun x => (measurable_side (mY _)).sub (measurable_arm (S.tame.meas x)))
      (.of_forall fun x => .of_forall fun w => by simp only [arm, side_sub]; ring)
  have P := (dA true).mul_sub_mul ((dA false).mul_sub_mul hY TY (S.arm_tame hd false))
    ((TY.side dp false).mul_one TY) (S.arm_tame hd true)
  have Q := (Tame.const (d := d) hδ).mul_sub_mul P
    ((TY.side dp true).mul_one ((TY.side dp false).mul_one TY)) (Tame.const (S.tδ.isBigO_one ℝ))
  have T := (((Tame.const (S.tq.isBigO_one ℝ)).one_mul hY).sub (dA true)).add Q
  filter_upwards [F.vanish (v := R) (T.congr (fun x => mR _) (by
    filter_upwards [S.eq] with x e
    filter_upwards [e] with w e
    dsimp only [R, arm]
    linear_combination -e))] with i h
  filter_upwards [h] with w h
  exact sub_eq_zero.mp h

/-- The defining properties pass to the fibre limit, with zero shift. -/
theorem Sol.limit (hd : 1 < (d:ℝ)) (F : Fibered l l₀ n τ)
    (S : Sol d l (fun x => q x.1) D τ y) (tq : Tendsto q l₀ (𝓝 1)) (mY : ∀ i, Measurable (Y i))
    (hY : Tame d l (fun x w => Y x.1 w - y x w) τ) (hδ : (fun x => δ x.1 - D x) =O[l] τ) :
    Sol d l₀ q δ (fun _ => 0) Y := by
  have TY : Tame d l (fun x => Y x.1) (fun _ => 1) := by
    simpa using (hY.weight (S.tτ.isBigO_one ℝ)).add S.tame
  -- a quantity c with c ≥ -O(τ) is nonnegative
  have sign {v : I → Env → ℝ} (mv : ∀ i, Measurable (v i)) {u : I × K → Env → ℝ}
      (hu : ∀ᶠ x in l, ∀ᵐ w ∂poisson d, 0 ≤ u x w)
      (h : Tame d l (fun x w => v x.1 w - u x w) τ) :
      ∀ᶠ i in l₀, ∀ᵐ w ∂poisson d, 0 ≤ v i w := by
    have T : Tame d l (fun x w => min (v x.1 w) 0) τ := by
      refine h.mono (fun x => (mv _).min measurable_const) (hu.mono fun x hx => ?_)
      filter_upwards [hx] with w hw
      rcases le_total 0 (v x.1 w) with a | a
      · rw [min_eq_right a, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left a, abs_of_nonpos a, abs_of_nonpos (by linarith)]
        linarith
    filter_upwards [F.vanish (v := fun i w => min (v i w) 0) T] with i e
    exact e.mono fun w e => min_eq_right_iff.mp e
  refine ⟨F.descend mY TY, sign mY S.nonneg hY, ?_, tq, ?_, tendsto_const_nhds, ?_,
    .of_forall fun _ => le_rfl, limit_equation hd F S mY TY hY hδ⟩
  · have T := F.vanish_const (c := fun i => (∫ w, Y i w ∂poisson d) - 1) (hY.integral.congr' (by
      filter_upwards [TY.integrable, S.tame.integrable, S.unit] with x h₁ h₂ u
      rw [integral_sub h₁ h₂, u]) .rfl)
    exact T.mono fun _ => sub_eq_zero.mp
  · refine F.descend_tendsto ?_
    simpa using (hδ.trans_tendsto S.tτ).add S.tδ
  · refine (sign (v := fun i _ => δ i) (u := fun x _ => D x) (fun _ => measurable_const)
      (S.δn.mono fun x h => .of_forall fun _ => h) (Tame.const hδ)).mono fun i h => ?_
    exact h.exists.choose_spec

/-- Fibres on which the shift vanishes and q is fixed have a limit. -/
theorem Sol.exists_limit (hd : 1 < (d:ℝ)) (F : Fibered l l₀ n τ)
    (S : Sol d l (fun x => q x.1) D τ y) (tq : Tendsto q l₀ (𝓝 1)) :
    ∃ (δ : I → ℝ) (Y : I → Env → ℝ), Sol d l₀ q δ (fun _ => 0) Y ∧
      Tame d l (fun x w => Y x.1 w - y x w) τ ∧ (fun x => δ x.1 - D x) =O[l] τ := by
  obtain ⟨c1, c2⟩ := (S.comp (pairs_left l)).lipschitz_q (S.comp (pairs_right l)) hd
    (ω := fun x => |τ (x.1, x.2.1)| + |τ (x.1, x.2.2)|)
    (by simp only [sub_self]; exact isBigO_zero _ _)
    (isBigO_of_abs fun x => (abs_sub _ _).trans_eq (add_comm _ _))
  obtain ⟨Y, mY, hY⟩ := F.complete S.tame.meas c1
  obtain ⟨δ, hδ⟩ := F.complete_const c2
  exact ⟨δ, Y, S.limit hd F tq mY hY hδ, hY, hδ⟩

end limit

/-! ### The stationary messages -/

/-- Base points (h,η) with h ≥ 0 and η > 0. -/
abbrev inner : Filter (ℝ × ℝ) := 𝓝[≥] 0 ×ˢ 𝓝[>] 0

lemma inner_edge : Tendsto (fun x : ℝ × ℝ => (1 - x.1, x.2)) inner edge := by
  have h : Tendsto (fun x : ℝ × ℝ => x.1) inner (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  exact (by simpa using h.const_sub 1 : Tendsto (fun x : ℝ × ℝ => 1 - x.1) inner (𝓝 1)).prodMk
    tendsto_snd

lemma inner_fibered (hd : 1 < (d:ℝ)) : Fibered inner (𝓝[≥] (0:ℝ)) (fun _ => 𝓝[>] (0:ℝ))
    (fun x => x.2 / mean d (1 - x.1) x.2) := by
  obtain ⟨C, hC⟩ := shift_rate hd
  refine ⟨tendsto_fst, fun s hs => (show ∀ᶠ x in inner, x ∈ s from hs).curry,
    .of_forall fun _ => inferInstance, fun _ => inferInstance, ?_⟩
  filter_upwards [(inner_edge.eventually (hC.and edge_pos)).curry, self_mem_nhdsWithin] with h hh h0
  have h0 : 0 ≤ h := h0
  have e0 : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have t := (e0.rpow_const (p := 2/3) (.inr (by norm_num))).const_mul C
  rw [Real.zero_rpow (by norm_num), mul_zero] at t
  refine squeeze_zero' (hh.mono fun η k => ?_) (hh.mono fun η k => k.1 (sub_le_self 1 h0)) t
  have p : 0 < 1 - h ∧ 0 < η := k.2
  exact div_nonneg p.2.le (mean_pos (z := (1-h, η)) p (by linarith)).le

/-- The unregularized solution curve at q = 1 - h, h ≥ 0 small, together with the
rate at which the stationary family approaches it. -/
theorem exists_curve (hd : 1 < (d:ℝ)) : ∃ (δ : ℝ → ℝ) (Y : ℝ → Env → ℝ),
    Sol d (𝓝[≥] 0) (fun h => 1 - h) δ (fun _ => 0) Y ∧
    Tame d inner (fun x w => Y x.1 w - amp d (1 - x.1, x.2) w) (fun x => x.2 / mean d (1 - x.1) x.2) ∧
    (fun x : ℝ × ℝ => δ x.1 - mean d (1 - x.1) x.2 ^ 2) =O[inner]
      (fun x => x.2 / mean d (1 - x.1) x.2) := by
  have t : Tendsto (fun h : ℝ => h) (𝓝[≥] 0) (𝓝 0) := nhdsWithin_le_nhds
  have t := t.const_sub 1
  rw [sub_zero] at t
  exact ((stationary_sol hd).comp inner_edge).exists_limit hd (inner_fibered hd) t

end SparseLaw.AmplitudeEdge
