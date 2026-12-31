module

public import SparseLaw.Edge.CoefficientValues
public import SparseLaw.Edge.CubicBalance
public import SparseLaw.Edge.Regularizer
public import SparseLaw.Edge.Taylor
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! The expansion of the edge mass 1 - F(1-h) to all orders.

Let T be the tail of the unregularized solution curve, which is smooth at 0+ with Taylor coefficients
`edgeCoefficient d` (`Edge/Taylor`). For fixed small h ≥ 0 the regularized tail tends to T h as η → 0
(`regularized_tail`). So 1 - F(1-h) = T h at the continuity points of F. Since F is monotone and T is
continuous, this holds for all small h ≥ 0, and F = 1 on [1, ∞). Hence 1 - F(1-h) is a smooth function
of h ≥ 0 at the edge (`model_taylor`).

The expansion `tailSeries_edgeCoefficient` is then Taylor's theorem (`TailSeries.of_smooth`). The coefficients
of such an expansion are unique, and they are successive right limits of residuals of F
(`TailSeries.residual`).

So F is of class C^k on some interval [1 - ρ_k, 1] for every k (`model_smooth`). For k = 1 this gives a continuous
density in q = |z|²/d near the edge. Its value at the edge is 1 - 1/d > 0, so it is positive nearby and F has no
atoms there (`model_density`). -/
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff Nat
noncomputable section
namespace SparseLaw.Stationary
open PoissonMoments AmplitudeEdge Stationary.Tree

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℝ≥0}

/-! ### The tail of the model is the tail of the solution curve -/

/-- For small fixed h ≥ 0 the regularized tail 1 - F_η(1-h) tends to the tail of the limit curve. -/
private lemma regularized_tail (hd : 1 < (d:ℝ)) : ∃ T : ℝ → ℝ, ContDiffWithinAt ℝ ∞ T (Ici 0) 0 ∧
    (∀ n, iteratedDerivWithin n T (Ici 0) 0 = n ! * edgeCoefficient d n) ∧
    ∀ᶠ h in 𝓝[≥] (0:ℝ), Tendsto (fun η => 1 - regularized d (1-h) η) (𝓝[>] 0) (𝓝 (T h)) := by
  have dp : 0 < (d:ℝ) := by linarith
  obtain ⟨δ, Y, S, hY, hδ⟩ := exists_curve hd
  obtain ⟨smooth, coeff⟩ := S.tail_taylor hd
  refine ⟨_, smooth, coeff, ?_⟩
  have A := (stationary_sol hd).comp inner_edge
  have TY : Tame d inner (fun x => Y x.1) (fun _ => 1) := S.tame.comp tendsto_fst
  let τ : ℝ × ℝ → ℝ := fun x => x.2 / mean d (1 - x.1) x.2
  have dt : Tame d inner (fun x w => side d false (Y x.1) w -
      arm d false τ (fun x => amp d (1 - x.1, x.2)) x w) τ :=
    ((hY.side dp false).sub (Tame.const (isBigO_refl τ inner))).congr
      (fun x => (measurable_side (S.tame.meas _)).sub (measurable_arm (A.tame.meas x)))
      (.of_forall fun x => .of_forall fun w => by simp only [arm, side_sub]; ring)
  have t := (TY.side dp false).mul_one TY
  have a := (A.arm_tame hd false).mul_one A.tame
  have E := ((Tame.const (d := d) hδ).mul_sub_mul (dt.mul_sub_mul hY TY (A.arm_tame hd false)) t
    (Tame.const (A.tδ.isBigO_one ℝ))).integral
  obtain ⟨C, hC⟩ := (E.congr' (f₂ := fun x => δ x.1 * (∫ w, side d false (Y x.1) w * Y x.1 w
      ∂poisson d) - (1 - regularized d (1-x.1) x.2)) (by
    filter_upwards [inner_edge.eventually (regularized_eq hd), t.integrable, a.integrable] with x r i j
    rw [integral_sub (i.const_mul _) (j.const_mul _), integral_const_mul, integral_const_mul, r]
    rfl) .rfl).bound
  filter_upwards [hC.curry, (inner_fibered hd).zero] with h b z
  have z : Tendsto (fun η => τ (h, η)) (𝓝[>] 0) (𝓝 0) := z
  simpa using (squeeze_zero_norm' b (by
    simpa only [norm_zero, mul_zero] using z.norm.const_mul C)).const_sub
    (δ h * ∫ w, side d false (Y h) w * Y h w ∂poisson d)

/-- The distribution function of a model is 1 on [1, ∞), and 1 - F(1-h) is a smooth curve for small
h ≥ 0. The coefficients of its Taylor series are `edgeCoefficient d`. -/
theorem model_taylor (P : Model μ d) (hd : 1 < (d:ℝ)) : (∀ q, 1 ≤ q → P.F q = 1) ∧
    ContDiffWithinAt ℝ ∞ (fun h => 1 - P.F (1-h)) (Ici 0) 0 ∧
    ∀ n, iteratedDerivWithin n (fun h => 1 - P.F (1-h)) (Ici 0) 0 = n ! * edgeCoefficient d n := by
  have dp : 0 < (d:ℝ) := by linarith
  obtain ⟨T, smooth, coeff, lim⟩ := regularized_tail hd
  have T0 : T 0 = 0 := by simpa [edgeCoefficient] using coeff 0
  obtain ⟨u, hu, -, c⟩ := smooth.contDiffOn (m := 0) (mod_cast le_top) (by simp)
  rw [insert_eq_of_mem self_mem_Ici] at hu
  obtain ⟨ρ, r0, H⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (inter_mem hu (inter_mem lim (Iio_mem_nhds zero_lt_one |> mem_nhdsWithin_of_mem_nhds)))
  have r0 : 0 < ρ := r0
  let G := fun q => 1 - T (max 0 (min (1-q) ρ))
  have cG : Continuous G := continuous_const.sub ((c.continuousOn.mono fun h m => (H m).1).comp_continuous
    (by fun_prop) fun q => ⟨le_max_left _ _, max_le r0.le (min_le_right _ _)⟩)
  have inside {h} (h0 : 0 ≤ h) (h1 : h ≤ ρ) : G (1-h) = 1 - T h := by simp [G, h0, h1]
  have outside {q} (hq : 1 ≤ q) : G q = 1 := by
    simp [G, T0, max_eq_left (min_le_of_left_le (sub_nonpos.mpr hq) : min (1-q) ρ ≤ 0)]
  have agree (q) (hq : 1-ρ < q) (cF : ContinuousAt P.F q) : P.F q = G q := by
    have q0 : 0 < q := by linarith [show ρ < 1 from (H ⟨r0.le, le_rfl⟩).2.2]
    refine tendsto_nhds_unique (P.convergence q q0 cF) (Tendsto.congr' (f₁ := regularized d q) ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with η he using (P.regularized_eq dp q0 he).symm
    rcases le_total 1 q with h | h
    · exact outside h ▸ regularized_exterior hd h
    · have m : 1-q ∈ Icc 0 ρ := ⟨sub_nonneg.mpr h, by linarith⟩
      simpa [← inside m.1 m.2] using (H m).2.1.const_sub 1
  have all (q) (hq : 1-ρ < q) : P.F q = G q := by
    have b := Curvature.extend_bound (M := P.F ∘ Homeomorph.addLeft (1-ρ))
      (P := fun x => G (1-ρ+x)) (R := fun _ => 0) (ε := q-(1-ρ)+1) (x := q-(1-ρ))
      (P.mono.comp fun x y h => by simpa using h) (by fun_prop) (by fun_prop)
      (fun x hx cx => by
        simp [agree (1-ρ+x) (by linarith [hx.1]) ((Homeomorph.comp_continuousAt_iff' _ _ _).mp cx)])
      ⟨by linarith, by linarith⟩
    simpa [sub_eq_zero] using b
  have e : (fun h => 1 - P.F (1-h)) =ᶠ[𝓝[≥] 0] T := by
    filter_upwards [Ico_mem_nhdsGE r0] with h hh
    rw [all _ (by linarith [hh.2]), inside hh.1 hh.2.le, sub_sub_cancel]
  have e0 := e.self_of_nhdsWithin self_mem_Ici
  exact ⟨fun q hq => (all q (by linarith)).trans (outside hq), smooth.congr_of_eventuallyEq e e0,
    fun n => (e.iteratedDerivWithin_eq e0).trans (coeff n)⟩

/-! ### Expansions of a distribution function at 1 -/

/-- One coefficient sequence works at every order. -/
def TailSeries (F : ℝ → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, (fun h => 1 - F (1-h) - ∑ k ∈ Finset.range (n+1), a k * h^k)
    =O[𝓝[>] (0:ℝ)] (fun h => h^(n+1))

/-- Recover each coefficient from the lower ones by a genuine right limit. -/
theorem TailSeries.next {F : ℝ → ℝ} {a : ℕ → ℝ} (s : TailSeries F a) (n : ℕ) :
    Tendsto (fun h => (1 - F (1-h) - ∑ k ∈ Finset.range n, a k * h^k) / h^n)
      (𝓝[>] (0:ℝ)) (𝓝 (a n)) := by
  obtain ⟨C, hC⟩ := (s n).bound
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have b : (fun h => (1 - F (1-h) - ∑ k ∈ Finset.range n, a k * h^k) / h^n - a n)
      =O[𝓝[>] (0:ℝ)] (fun h => h) := by
    apply IsBigO.of_bound C
    filter_upwards [hC, self_mem_nhdsWithin] with x hx xp
    change 0 < x at xp
    have hn := (pow_pos xp n).ne'
    rw [div_sub' hn, norm_div, div_le_iff₀ (norm_pos_iff.mpr hn)]
    rw [Finset.sum_range_succ, ← sub_sub, pow_succ', norm_mul, ← mul_assoc] at hx
    simpa only [mul_comm] using hx
  simpa using (b.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)).norm

/-- Remove the constant term and divide by h at each step. Only a right
limit is used, so the definition also works across jumps of the CDF. -/
def tailResidual (F : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun h => 1 - F (1-h)
  | n+1 => fun h => (tailResidual F n h - limUnder (𝓝[>] 0) (tailResidual F n)) / h

/-- The limits of the residuals. -/
def tailCoefficient (F : ℝ → ℝ) (n : ℕ) :=
  limUnder (𝓝[>] 0) (tailResidual F n)

/-- All limits in the recursion exist and recover the expansion coefficients. -/
theorem TailSeries.residual {F : ℝ → ℝ} {a : ℕ → ℝ} (s : TailSeries F a) (n : ℕ) :
    Tendsto (tailResidual F n) (𝓝[>] 0) (𝓝 (a n)) ∧ tailCoefficient F n = a n := by
  have eq (k : ℕ) : tailResidual F k =ᶠ[𝓝[>] 0]
      fun h => (1 - F (1-h) - ∑ i ∈ Finset.range k, a i * h^i) / h^k := by
    induction k with
    | zero => simp [tailResidual]
    | succ k ih =>
      have lim := ((s.next k).congr' ih.symm).limUnder_eq
      filter_upwards [ih, self_mem_nhdsWithin] with h he hp
      change 0 < h at hp
      simp only [tailResidual, he, lim, Finset.sum_range_succ, pow_succ]
      field_simp
      ring
  have H := (s.next n).congr' (eq n).symm
  exact ⟨H, H.limUnder_eq⟩

/-- A distribution function has at most one tail series. -/
theorem TailSeries.unique {F : ℝ → ℝ} {a b : ℕ → ℝ}
    (s : TailSeries F a) (t : TailSeries F b) : a = b :=
  funext fun n => (s.residual n).2.symm.trans (t.residual n).2

/-- Taylor's theorem: a smooth tail has an expansion of every order. -/
theorem TailSeries.of_smooth {F : ℝ → ℝ} (h : ContDiffWithinAt ℝ ∞ (fun h => 1 - F (1-h)) (Ici 0) 0) :
    TailSeries F (fun n => iteratedDerivWithin n (fun h => 1 - F (1-h)) (Ici 0) 0 / n !) := fun n => by
  obtain ⟨u, hu, -, c⟩ := h.contDiffOn (m := (n+1 : ℕ)) (mod_cast le_top) (by simp)
  rw [insert_eq_of_mem self_mem_Ici] at hu
  obtain ⟨ρ, r0, H⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hu
  have near := nhdsWithin_Icc_eq_nhdsGE (show 0 < ρ from r0)
  have o := taylor_isLittleO (convex_Icc 0 ρ) ⟨le_rfl, (show 0 < ρ from r0).le⟩ (c.mono H)
  have germ (k : ℕ) (f : ℝ → ℝ) :
      iteratedDerivWithin k f (Icc 0 ρ) 0 = iteratedDerivWithin k f (Ici 0) 0 := by
    unfold iteratedDerivWithin
    rw [iteratedFDerivWithin_congr_set (nhdsWithin_eq_iff_eventuallyEqSet.mp near)]
  simp only [taylor_within_apply, germ, sub_zero, smul_eq_mul, near, Finset.sum_range_succ _ (n+1)] at o
  refine ((o.isBigO.mono (nhdsWithin_mono _ Ioi_subset_Ici_self)).add (isBigO_const_mul_self
    (iteratedDerivWithin (n+1) (fun h => 1 - F (1-h)) (Ici 0) 0 / (n+1)!) _ _)).congr_left fun h => ?_
  simp only [div_eq_inv_mul, mul_right_comm _ _ (h ^ _)]
  ring

variable (P : Model μ d) (hd : 1 < (d:ℝ))
include hd

/-- The expansion to all orders: the coefficients of the tail are given by the recursion in d alone. -/
theorem tailSeries_edgeCoefficient : TailSeries P.F (edgeCoefficient d) := by
  obtain ⟨-, smooth, coeff⟩ := model_taylor P hd
  convert TailSeries.of_smooth smooth using 2 with n
  rw [coeff, mul_div_cancel_left₀ _ (by positivity)]

/-- The two leading terms, for arbitrary radii and with an O(h³) error, given a
tree model. -/
theorem edge_quadratic : (fun h => 1-P.F (1-h) - (((d:ℝ)-1)/d*h + (d+2:ℝ)/(d*(d+1:ℝ))*h^2))
      =O[𝓝[>] (0:ℝ)] (fun h => h^3) := by
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, show edgeCoefficient d 0 = 0 by rfl,
    edgeCoefficient_one hd, edgeCoefficient_two hd, zero_mul, zero_add, pow_one] using
    tailSeries_edgeCoefficient P hd 2

/-- The expansion as one series, including uniqueness beyond the quadratic term. -/
theorem existsUnique_tailSeries : ∃! a : ℕ → ℝ, TailSeries P.F a ∧ a 0 = 0 ∧ a 1 = ((d:ℝ)-1)/d ∧
    a 2 = (d+2:ℝ)/(d*(d+1:ℝ)) :=
  ⟨edgeCoefficient d, ⟨tailSeries_edgeCoefficient P hd, rfl, edgeCoefficient_one hd,
    edgeCoefficient_two hd⟩, fun _ t => t.1.unique (tailSeries_edgeCoefficient P hd)⟩

/-- The successive right limits are the values of the recursion. -/
theorem tailCoefficient_eq : tailCoefficient P.F = edgeCoefficient d :=
  funext fun n => ((tailSeries_edgeCoefficient P hd).residual n).2

end SparseLaw.Stationary

namespace SparseLaw.AmplitudeEdge
open Stationary

variable {d : ℝ≥0} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- C^k regularity up to the edge from inside, for every k, with the edge coefficients as the
one-sided derivatives. The neighbourhood depends on k. -/
theorem model_smooth (P : Model μ d) (hd : 1 < (d:ℝ)) :
    (∀ k : ℕ, ∃ ρ > 0, ContDiffOn ℝ k P.F (Icc (1-ρ) 1)) ∧
    (∀ q, 1 ≤ q → P.F q = 1) ∧
    ∃ T : ℝ → ℝ, (∀ᶠ h in 𝓝[≥] (0:ℝ), P.F (1-h) = 1 - T h) ∧
      ∀ n, iteratedDerivWithin n T (Ici 0) 0 = n ! * edgeCoefficient d n := by
  obtain ⟨one, smooth, coeff⟩ := model_taylor P hd
  refine ⟨fun k => ?_, one, _, .of_forall fun h => (sub_sub_cancel _ _).symm, coeff⟩
  obtain ⟨u, hu, -, c⟩ := smooth.contDiffOn (m := k) (mod_cast le_top) (by simp)
  rw [insert_eq_of_mem self_mem_Ici] at hu
  obtain ⟨ρ, r0, H⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hu
  refine ⟨ρ, r0, ?_⟩
  simpa [Function.comp_def] using contDiffOn_const (c := (1:ℝ)).sub (c.comp (s := Icc (1-ρ) 1)
    (f := fun q => 1 - q) (by fun_prop) fun q hq => H ⟨by linarith [hq.2], by linarith [hq.1]⟩)

/-- A continuous positive density in q = |z|²/d on a neighbourhood of the edge. -/
theorem model_density (P : Model μ d) (hd : 1 < (d:ℝ)) : ∃ ρ > 0, ∃ f : ℝ → ℝ,
    ContinuousOn f (Icc (1-ρ) 1) ∧ (∀ q ∈ Icc (1-ρ) 1, 0 < f q) ∧ f 1 = 1 - 1/(d:ℝ) ∧
    (∀ q ∈ Icc (1-ρ) 1, HasDerivWithinAt P.F (f q) (Icc (1-ρ) 1) q) ∧
    ∀ a ∈ Icc (1-ρ) 1, ∀ b ∈ Icc (1-ρ) 1, a ≤ b → P.F b - P.F a = ∫ q in a..b, f q := by
  have dp : 0 < (d:ℝ) := by linarith
  obtain ⟨-, smooth, coeff⟩ := model_taylor P hd
  obtain ⟨ρ, r0, c⟩ := (model_smooth P hd).1 1
  let f := derivWithin P.F (Icc (1-ρ) 1)
  have lt : 1 - ρ < 1 := by linarith
  have mem1 : (1:ℝ) ∈ Icc (1-ρ) 1 := ⟨lt.le, le_rfl⟩
  have cf : ContinuousOn f (Icc (1-ρ) 1) := c.continuousOn_derivWithin (uniqueDiffOn_Icc lt) le_rfl
  have df (q) (hq : q ∈ Icc (1-ρ) 1) : HasDerivWithinAt P.F (f q) (Icc (1-ρ) 1) q :=
    (c.differentiableOn one_ne_zero q hq).hasDerivWithinAt
  have f1 : f 1 = 1 - 1/(d:ℝ) := by
    have D := (smooth.differentiableWithinAt (by simp)).hasDerivWithinAt
    rw [← iteratedDerivWithin_one, coeff, edgeCoefficient_one hd] at D
    have D := ((HasDerivWithinAt.comp (1:ℝ) (h := fun q : ℝ => 1 - q) (by simpa using D)
      ((hasDerivWithinAt_id 1 _).const_sub 1)
      fun q (hq : q ∈ Icc (1-ρ) 1) => sub_nonneg.mpr hq.2).const_sub 1).congr (f₁ := P.F)
        (fun q _ => by simp) (by simp)
    rw [(uniqueDiffOn_Icc lt 1 mem1).eq_deriv _ (df 1 mem1) D]
    field_simp
  have pos : ∀ᶠ q in 𝓝[Icc (1-ρ) 1] 1, 0 < f q := (cf 1 mem1).eventually_const_lt
    (by rw [f1, sub_pos, div_lt_one dp]; exact hd)
  rw [nhdsWithin_Icc_eq_nhdsLE lt] at pos
  obtain ⟨l, hl, H⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp (inter_mem pos (Icc_mem_nhdsLE lt))
  refine ⟨1-l, sub_pos.mpr hl, f, ?_⟩
  rw [sub_sub_cancel]
  refine ⟨cf.mono fun q hq => (H hq).2, fun q hq => (H hq).1, f1,
    fun q hq => (df q (H hq).2).mono fun q hq => (H hq).2, fun a ha b hb ab => ?_⟩
  have s : Icc a b ⊆ Icc (1-ρ) 1 := (Icc_subset_Icc ha.1 hb.2).trans fun q hq => (H hq).2
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab (c.continuousOn.mono s)
    (fun q hq => ?_) ((cf.mono s).intervalIntegrable_of_Icc ab)).symm
  exact (df q (s ⟨hq.1.le, hq.2.le⟩)).hasDerivAt
    (Icc_mem_nhds ((s ⟨le_rfl, ab⟩).1.trans_lt hq.1) (hq.2.trans_le (s ⟨ab, le_rfl⟩).2))

end SparseLaw.AmplitudeEdge
