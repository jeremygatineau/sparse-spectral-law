module

public import Mathlib.Analysis.Calculus.Taylor
public import SparseLaw.Edge.Coefficients
public import SparseLaw.Edge.Smooth
public import Mathlib.Probability.Independence.Integration

@[expose] public section


/-! The Taylor series of the edge tail.

The unregularized solution curve h ↦ (δ h, Y h) at q = 1 - h is smooth up to h = 0 (`Sol.smooth`), so
the scale δ, the moments A k = E s^k and the kernels K a b j = E t^a s^b/(q + δ s t)^j are smooth
functions of h ≥ 0. Here s = S Y and t = S'Y are the two child sums. For each small h they satisfy
exact identities: independence of the sides, the equation of Y, its mean and the Poisson moment
recursion `side_moment`.

The map `taylor` from smooth functions at 0+ to power series is a homomorphism of algebras. It turns
these identities into an `EdgeSystem`, whose solution is known. The main theorem `Sol.tail_taylor`
says that the tail T h = δ E[t Y] is smooth with the derivatives n! `edgeCoefficient d n` at 0. -/
open MeasureTheory ProbabilityTheory Filter Topology Set PowerSeries
open scoped NNReal ContDiff Nat
noncomputable section
namespace SparseLaw

/-! ### Taylor series at 0+ -/

/-- The functions that are smooth on h ≥ 0 at the point 0. -/
def SmoothAtZero : Subalgebra ℝ (ℝ → ℝ) where
  carrier := {f | ContDiffWithinAt ℝ ∞ f (Ici 0) 0}
  mul_mem' h g := mem_ofPred.mpr ((mem_ofPred.mp h).mul (mem_ofPred.mp g))
  add_mem' h g := mem_ofPred.mpr ((mem_ofPred.mp h).add (mem_ofPred.mp g))
  algebraMap_mem' _ := mem_ofPred.mpr contDiffWithinAt_const

lemma mem_smooth {f : ℝ → ℝ} : f ∈ SmoothAtZero ↔ ContDiffWithinAt ℝ ∞ f (Ici 0) 0 :=
  mem_ofPred

private lemma order (f : SmoothAtZero) (n : ℕ) : ContDiffWithinAt ℝ n f.1 (Ici 0) 0 :=
  contDiffWithinAt_infty.mp (mem_smooth.mp f.2) n

/-- The Taylor series at 0, from one-sided derivatives. -/
def taylor : SmoothAtZero →ₐ[ℝ] ℝ⟦X⟧ :=
  .ofLinearMap
    { toFun f := .mk fun n => iteratedDerivWithin n f.1 (Ici 0) 0 / (n !)
      map_add' f g := by
        ext n
        simp only [coeff_mk, map_add, ← add_div]
        exact congrArg (· / _) (iteratedDerivWithin_add self_mem_Ici (uniqueDiffOn_Ici 0)
          (order f n) (order g n))
      map_smul' c f := by
        ext n
        simp only [coeff_mk, coeff_smul, RingHom.id_apply, smul_eq_mul, ← mul_div_assoc]
        exact congrArg (· / _) (iteratedDerivWithin_const_smul_field c f.1) }
    (by
      ext n
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, coeff_one]
      change iteratedDerivWithin n (fun _ => (1:ℝ)) _ _ / _ = _
      rw [iteratedDerivWithin_const]
      cases n <;> simp)
    fun f g => by
      ext n
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, coeff_mul]
      change iteratedDerivWithin n (f.1 * g.1) _ _ / _ = _
      rw [iteratedDerivWithin_mul self_mem_Ici (uniqueDiffOn_Ici 0) (order f n) (order g n),
        Finset.sum_div, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Nat.cast_choose ℝ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      have : (n ! : ℝ) ≠ 0 := by positivity
      field_simp

lemma coeff_taylor (f : SmoothAtZero) (n : ℕ) :
    coeff n (taylor f) = iteratedDerivWithin n f.1 (Ici 0) 0 / n ! := by
  exact coeff_mk n fun n => iteratedDerivWithin n f.1 (Ici 0) 0 / (n !)

/-- The Taylor series depends only on the germ at 0+. -/
lemma taylor_congr {f g : SmoothAtZero} (h : ∀ᶠ x in 𝓝[≥] (0:ℝ), f.1 x = g.1 x) :
    taylor f = taylor g := by
  ext n
  rw [coeff_taylor, coeff_taylor, Filter.EventuallyEq.iteratedDerivWithin_eq h
    (h.self_of_nhdsWithin self_mem_Ici)]

/-- The function h as an element of `SmoothAtZero`. -/
def smoothId : SmoothAtZero := ⟨fun h => h, mem_smooth.mpr contDiffWithinAt_id⟩

lemma taylor_id : taylor smoothId = X := by
  ext n
  rw [coeff_taylor, smoothId, iteratedDerivWithin_fun_id self_mem_Ici (uniqueDiffOn_Ici 0), coeff_X]
  rcases n with _ | _ | n <;> simp

namespace AmplitudeEdge
open PoissonMoments Stationary Stationary.Tree

/-! ### Moments of the child sums -/

variable {d : ℝ≥0}

/-- The moment recursion of a Poisson sum: E s^(k+1) = Σ_i C(k,i) d^(-i) E y^(i+1) E s^(k-i). -/
lemma side_moment (hd : 0 < (d:ℝ)) {y : Env → ℝ} (my : Measurable y) (hy : ∀ᵐ w ∂poisson d, 0 ≤ y w)
    (k : ℕ) (iy : ∀ i ∈ Finset.range (k+1), Integrable (fun w => y w ^ (i+1)) (poisson d))
    (iS : ∀ i ∈ Finset.range (k+1), Integrable (fun w => side d true y w ^ i) (poisson d)) :
    ∫ w, side d true y w ^ (k+1) ∂poisson d = ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) / d^i *
      ((∫ w, y w ^ (i+1) ∂poisson d) * ∫ w, side d true y w ^ (k-i) ∂poisson d) := by
  have S := (root_step d 0 my).2
  let c := fun i => (k.choose i : ℝ) / (d:ℝ)^i
  let x := fun i : ℕ => ∫ w, y w ^ (i+1) ∂poisson d
  have M := (side_mixture my true).mecke_pow S.measurable S.iid S.children hy le_rfl hd
    (measurable_side my).aemeasurable (side_nonneg hy) k (P := fun u => ∑ i ∈ Finset.range (k+1),
      c i * u^(k-i) * x i) ⟨iS k (by simp), rfl⟩ (fun u => ?_)
    (s := ∑ i ∈ Finset.range (k+1), c i * (x i * ∫ w, side d true y w ^ (k-i) ∂poisson d)) ?_
  · simpa using M.eq
  · have e (w) : y w * (u + y w / d)^k = ∑ i ∈ Finset.range (k+1), c i * u^(k-i) * y w ^ (i+1) := by
      rw [add_comm u, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [c]; rw [div_pow, pow_succ]; ring
    simp only [e]
    exact ⟨integrable_finsetSum _ fun i hi => (iy i hi).const_mul _, by
      rw [integral_finsetSum _ fun i hi => (iy i hi).const_mul _]
      simp only [integral_const_mul, x]⟩
  · have I (i) (hi : i ∈ Finset.range (k+1)) :=
      ((iS (k-i) (Finset.mem_range.mpr (by omega))).const_mul (c i)).mul_const (x i)
    refine ⟨integrable_finsetSum _ I, ?_⟩
    rw [integral_finsetSum _ I]
    simp only [integral_mul_const, integral_const_mul]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The two child sums are independent and have the same law. -/
lemma side_product {y : Env → ℝ} (my : Measurable y) (a b : ℕ) :
    ∫ w, side d false y w ^ a * side d true y w ^ b ∂poisson d =
      (∫ w, side d true y w ^ a ∂poisson d) * ∫ w, side d true y w ^ b ∂poisson d := by
  have mp (n : ℕ) : Measurable fun x : ℝ => x^n := by fun_prop
  have S := (root_step d 0 my).2
  have e : ∫ w, side d false y w ^ a ∂poisson d = ∫ w, side d true y w ^ a ∂poisson d :=
    (S.copies.comp (mp a)).integral_eq
  rw [← e]
  exact (((vside_side my).indep my).symm.comp (mp a) (mp b)).integral_fun_mul_eq_mul_integral
    ((mp a).comp (measurable_side my)).aestronglyMeasurable
    ((mp b).comp (measurable_side my)).aestronglyMeasurable

/-! ### The solution curve -/

/-- The intermediate series for δ/h, A and K satisfy the same recursion as the tail.
The reciprocal is written as (1 - δ t Y)/(1 - h) using the message equation. -/
theorem Sol.kernel_taylor (hd : 1 < (d:ℝ)) {δ : ℝ → ℝ} {Y : ℝ → Env → ℝ}
    (S : Sol d (𝓝[≥] 0) (fun h => 1 - h) δ (fun _ => 0) Y) :
    ∃ (Δ : SmoothAtZero) (K : ℕ → ℕ → ℕ → SmoothAtZero) (u : ℝ⟦X⟧),
      Δ.1 = δ ∧ taylor Δ = X * u ∧
      (∀ a b j h, (K a b j).1 h = ∫ w, side d false (Y h) w ^ a * side d true (Y h) w ^ b *
        (1/(1-h) * (1 - δ h * (side d false (Y h) w * Y h w))) ^ j ∂poisson d) ∧
      EdgeSystem d u (fun k => taylor (K 0 k 0)) (fun a b j => taylor (K a b j)) ∧
      ∀ᶠ h in 𝓝[≥] 0, δ h * (∫ w, side d false (Y h) w * Y h w ∂poisson d) = (Δ * K 1 1 1).1 h := by
  have dp : 0 < (d:ℝ) := by linarith
  let P : ℝ → Env → ℝ := fun h w => 1/(1-h) * (1 - δ h * (side d false (Y h) w * Y h w))
  let f : ℕ → ℕ → ℕ → ℝ → Env → ℝ := fun a b j h w =>
    side d false (Y h) w ^ a * side d true (Y h) w ^ b * P h w ^ j
  -- With Y = s P the kernels K a b j are the means of f a b j. All these functions are smooth.
  let l : Filter (Unit × ℝ) := comap Prod.snd (𝓝[≥] 0)
  have t : Tendsto Prod.snd l (𝓝[≥] (0:ℝ)) := tendsto_comap
  have sY := (S.comp t).smooth (τ := fun _ => 0) hd
  have sf (a b j k) : Smooth d k l (fun x => f a b j x.2) := by
    have s (c) := (sY k).1.side dp c
    exact (((s false).pow a).mul ((s true).pow b)).mul (((Smooth.inv
      (t.mono_right nhdsWithin_le_nhds)).mul ((Smooth.const 1).sub ((sY k).2.mul
        ((s false).mul (sY k).1)))).pow j)
  have int (a b j) : ∀ᶠ h in 𝓝[≥] 0, Integrable (f a b j h) (poisson d) :=
    (eventually_comap.mp (sf a b j 0).tame.integrable).mono fun h H => H ((), h) rfl
  let K (a b j : ℕ) : SmoothAtZero := ⟨fun h => ∫ w, f a b j h w ∂poisson d,
    mem_smooth.mpr (Smooth.contDiffWithinAt (d := d) fun k => (sf a b j k).integral)⟩
  let Δ : SmoothAtZero := ⟨δ, mem_smooth.mpr (Smooth.contDiffWithinAt (d := d) fun k => (sY k).2)⟩
  -- the equation, solved for Y
  have small : ∀ᶠ h : ℝ in 𝓝[≥] 0, 0 < 1 - h := S.tq.eventually (lt_mem_nhds zero_lt_one)
  have eq : ∀ᶠ h in 𝓝[≥] 0, ∀ᵐ w ∂poisson d, Y h w = side d true (Y h) w * P h w := by
    filter_upwards [S.eq, small] with h e p
    filter_upwards [e] with w e
    simp only [zero_add] at e
    have := p.ne'
    simp only [P]
    field_simp
    linear_combination e
  have zero : taylor (K 0 0 0) = 1 := by
    rw [← map_one taylor]
    exact taylor_congr (.of_forall fun h => by simp [K, f])
  have δ0 : constantCoeff (taylor Δ) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylor]
    have : δ 0 = 0 := by
      by_contra h
      exact (S.tδ.eventually_ne (Ne.symm h)).self_of_nhdsWithin self_mem_Ici rfl
    simpa [Δ] using this
  obtain ⟨u, hu⟩ := X_dvd_iff.mpr δ0
  have E : EdgeSystem d u (fun k => taylor (K 0 k 0)) (fun a b j => taylor (K a b j)) := by
    refine ⟨zero, ?_, fun a b => ?_, fun a b j => ?_, fun k => ?_, ?_⟩
    · -- E s = E Y = 1
      rw [← map_one taylor]
      refine taylor_congr ?_
      filter_upwards [S.unit, S.tame.integrable] with h e i
      simpa [K, f] using (integral_side dp (S.tame.meas h) i).trans e
    · -- the sides are independent
      rw [← map_mul]
      exact taylor_congr (.of_forall fun h => by simpa [K, f] using side_product (S.tame.meas h) a b)
    · -- P = 1 + h P - δ t s P, multiplied by t^a s^b P^j
      have e : taylor (K a b (j+1)) =
          taylor (K a b j + (smoothId * K a b (j+1) - Δ * K (a+1) (b+1) (j+1))) := by
        refine taylor_congr ?_
        filter_upwards [small, eq, int a b j, int a b (j+1), int (a+1) (b+1) (j+1)]
          with h p e i₁ i₂ i₃
        have M := (Mean.mk i₁ rfl).add (((Mean.mk i₂ rfl).scale h).sub ((Mean.mk i₃ rfl).scale (δ h)))
        refine Eq.trans (integral_congr_ae ?_) M.eq
        filter_upwards [e] with w e
        have := p.ne'
        have q : P h w = 1 + h * P h w - δ h * (side d false (Y h) w * (side d true (Y h) w * P h w)) := by
          rw [← e]; simp only [P]; field_simp; ring
        simp only [f, pow_succ]
        linear_combination (side d false (Y h) w ^ a * side d true (Y h) w ^ b * P h w ^ j) * q
      refine e.trans ?_
      rw [map_add, map_sub, map_mul, map_mul, taylor_id, hu]
      ring
    · -- the Poisson recursion, with Y = s P
      have e : taylor (K 0 (k+1) 0) = taylor (∑ i ∈ Finset.range (k+1),
          ((k.choose i : ℝ) / d^i) • (K 0 (i+1) (i+1) * K 0 (k-i) 0)) := by
        refine taylor_congr ?_
        filter_upwards [S.nonneg, eq,
          (Finset.eventually_all (Finset.range (k+1))).mpr fun i _ => int 0 i 0,
          (Finset.eventually_all (Finset.range (k+1))).mpr fun i _ => int 0 (i+1) (i+1)]
          with h y0 e i₁ i₂
        have p (i) : (fun w => Y h w ^ (i+1)) =ᵐ[poisson d] f 0 (i+1) (i+1) h :=
          e.mono fun w e => by simp only [f, pow_zero, one_mul]; rw [e, mul_pow]
        have M := side_moment dp (S.tame.meas h) y0 k (fun i m => (i₂ i m).congr (p i).symm)
          (fun i m => by simpa [f] using i₁ i m)
        simp only [integral_congr_ae (p _)] at M
        simpa [K, f, Finset.sum_apply] using M
      rw [e, map_sum]
      simp only [map_smul, map_mul, smul_eq_C_mul]
    · -- the mean of the equation: h = δ E[s t Y]
      refine X_mul_cancel ?_
      rw [← mul_assoc, ← hu, mul_one, ← map_mul, ← taylor_id]
      refine taylor_congr ?_
      filter_upwards [S.balance hd, eq] with h b e
      refine Eq.trans (congrArg (δ h * ·) (integral_congr_ae ?_)) (b.symm.trans (by simp [smoothId]))
      filter_upwards [e] with w e
      simp only [arm, zero_add]
      rw [e]
      simp only [f]; ring
  have T : ∀ᶠ h in 𝓝[≥] 0, δ h * (∫ w, side d false (Y h) w * Y h w ∂poisson d) = (Δ * K 1 1 1).1 h := by
    filter_upwards [eq] with h e
    refine congrArg (δ h * ·) (integral_congr_ae ?_)
    filter_upwards [e] with w e
    simp only [f, pow_one, mul_assoc]
    rw [← e]
  exact ⟨Δ, K, u, rfl, hu, fun _ _ _ _ => rfl, E, T⟩

/-- The tail T h = δ E[t Y] along the solution curve is smooth up to the edge h = 0, and the recursion
gives its derivatives there. -/
theorem Sol.tail_taylor (hd : 1 < (d:ℝ)) {δ : ℝ → ℝ} {Y : ℝ → Env → ℝ}
    (S : Sol d (𝓝[≥] 0) (fun h => 1 - h) δ (fun _ => 0) Y) :
    ContDiffWithinAt ℝ ∞ (fun h => δ h * ∫ w, side d false (Y h) w * Y h w ∂poisson d) (Ici 0) 0 ∧
    ∀ n, iteratedDerivWithin n (fun h => δ h * ∫ w, side d false (Y h) w * Y h w ∂poisson d)
      (Ici 0) 0 = n ! * edgeCoefficient d n := by
  obtain ⟨Δ, K, u, _, hu, _, E, T⟩ := S.kernel_taylor hd
  refine ⟨(mem_smooth.mp (Δ * K 1 1 1).2).congr_of_eventuallyEq T
    (T.self_of_nhdsWithin self_mem_Ici), fun n => ?_⟩
  rw [Filter.EventuallyEq.iteratedDerivWithin_eq T (T.self_of_nhdsWithin self_mem_Ici),
    ← E.tail hd, ← mul_assoc, ← hu, ← map_mul, coeff_taylor, mul_div_cancel₀ _ (by positivity)]

end AmplitudeEdge
end SparseLaw
