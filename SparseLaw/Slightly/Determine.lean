module

public import SparseLaw.Slightly.Double
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # A law on [0,∞] is determined by the means of X/(X+t)

Let T_t(X) = t/(X+t). Then d/dt T_tⁿ = n T_tⁿ (1 - T_t)/t, so the means of T_tⁿ for all t > 0 determine the
means of T_tⁿ⁺¹. By induction all moments of T_1 are determined, and T_1 is a homeomorphism of [0,∞] onto
[0,1] (`ext_RR`).

A function that is averaged over an exponential scale satisfies a first order equation in log t (`average`):
R_t = E[R_u - κ D_u] for u = t exp(-κ S), where D_u is the derivative of R_u in log X. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly

variable {t : ℝ} {X : ℝ≥0∞} {ρ ρ' : Measure ℝ≥0∞} [IsFiniteMeasure ρ] [IsFiniteMeasure ρ']

/-- The derivative of X/(X+t) in t. -/
lemma RR_deriv (ht : 0 < t) (X : ℝ≥0∞) : HasDerivAt (fun u => RR u X) (-(DD t X)/t) t := by
  by_cases h : X = ∞
  · simpa [RR, DD, h] using hasDerivAt_const t (1:ℝ)
  · have x0 : 0 ≤ X.toReal := ENNReal.toReal_nonneg
    simp only [RR, DD, lift_of _ _ h, Rt, Dt]
    have : HasDerivAt (fun u => X.toReal/(X.toReal+u)) _ t :=
      (((hasDerivAt_id t).const_add X.toReal).inv (by simp only [id_eq]; positivity)).const_mul X.toReal
    refine this.congr_deriv ?_
    simp only [id_eq]
    field_simp

private lemma pow_eq (h : ∀ t > 0, ∫ X, RR t X ∂ρ = ∫ X, RR t X ∂ρ') (m : ρ univ = ρ' univ) (n : ℕ) :
    ∀ t > 0, ∫ X, (1 - RR t X)^n ∂ρ = ∫ X, (1 - RR t X)^n ∂ρ' := by
  have m' : ρ.real univ = ρ'.real univ := by simp [Measure.real, m]
  have c {n : ℕ} {t : ℝ} (ht : 0 < t) : Continuous fun X => (1 - RR t X)^n :=
      (continuous_const.sub (RR_cont ht)).pow n
  have D {n : ℕ} (ν : Measure ℝ≥0∞) [IsFiniteMeasure ν] {t : ℝ} (ht : 0 < t) :
      HasDerivAt (fun u => ∫ X, (1 - RR u X)^(n+1) ∂ν)
        (((n+1:ℕ):ℝ)/t * (∫ X, (1 - RR t X)^(n+1) ∂ν - ∫ X, (1 - RR t X)^(n+2) ∂ν)) t := by
    have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (s := Ioi (t/2)) (x₀ := t)
      (F := fun u X => (1 - RR u X)^(n+1))
          (F' := fun u X => ((n+1:ℕ):ℝ)/u * ((1 - RR u X)^(n+1) - (1 - RR u X)^(n+2)))
      (bound := fun _ => ((n+1:ℕ):ℝ)/(t/2) * 1) (Ioi_mem_nhds (half_lt_self ht))
      ((lt_mem_nhds ht).mono fun u hu => (c hu).aestronglyMeasurable) (int_cont (c ht))
      (((c ht).sub (c ht)).const_mul _).aestronglyMeasurable (.of_forall fun X u hu => ?_)
          (integrable_const _)
      (.of_forall fun X u hu => ?_)).2
    · rwa [integral_const_mul, integral_sub (int_cont (c ht)) (int_cont (c ht))] at this
    · have hu : t/2 < u := hu
      have u0 : 0 < u := by linarith
      obtain ⟨a, b⟩ := RR_mem u0 X
      have p1 : (1 - RR u X)^(n+1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have p2 : (1 - RR u X)^(n+2) ≤ (1 - RR u X)^(n+1) :=
          pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
      have p3 : 0 ≤ (1 - RR u X)^(n+2) := pow_nonneg (by linarith) _
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (by linarith))]
      exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hu.le) (by linarith)
          (by linarith) (by positivity)
    · have hu : t/2 < u := hu
      have u0 : 0 < u := by linarith
      have : HasDerivAt (fun u => (1 - RR u X)^(n+1)) _ u := ((RR_deriv u0 X).const_sub 1).pow (n+1)
      refine this.congr_deriv ?_
      rw [DD_eq u0, Nat.add_sub_cancel]
      field_simp
      ring
  induction n with
  | zero => intro t _; simp [m']
  | succ n ih =>
    rcases n with _ | n
    · intro t ht
      simp only [zero_add, pow_one]
      rw [integral_sub (integrable_const _) (int_cont (RR_cont ht)),
          integral_sub (integrable_const _) (int_cont (RR_cont ht)), h t ht]
      simp [m']
    · intro t ht
      have e : (fun u => ∫ X, (1 - RR u X)^(n+1) ∂ρ) =ᶠ[𝓝 t] fun u => ∫ X, (1 - RR u X)^(n+1) ∂ρ' :=
        (lt_mem_nhds ht).mono fun u hu => ih u hu
      have := (D ρ ht).unique ((D ρ' ht).congr_of_eventuallyEq e)
      have := mul_left_cancel₀ (by positivity) this
      linarith [ih t ht]

/-- The function 1/(1+X) on [0,∞], as a bounded function. -/
private def th : BoundedContinuousFunction ℝ≥0∞ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun X => 1 - RR 1 X, continuous_const.sub (RR_cont one_pos)⟩

/-- Polynomials in 1/(1+X). -/
private def alg : StarSubalgebra ℝ (BoundedContinuousFunction ℝ≥0∞ ℝ) where
  carrier := {f | ∃ P : Polynomial ℝ, ∀ X, f X = P.eval (th X)}
  mul_mem' := by rintro f g ⟨P, hP⟩ ⟨Q, hQ⟩; exact ⟨P*Q, fun X => by simp [hP, hQ]⟩
  add_mem' := by rintro f g ⟨P, hP⟩ ⟨Q, hQ⟩; exact ⟨P+Q, fun X => by simp [hP, hQ]⟩
  algebraMap_mem' r := ⟨Polynomial.C r, fun X => by simp⟩
  star_mem' := by rintro f ⟨P, hP⟩; exact ⟨P, fun X => by simp [hP]⟩

lemma RR_inj : Function.Injective (RR 1) := by
  have s {X : ℝ≥0∞} (h : X ≠ ∞) : RR 1 X = 1 - 1/(X.toReal+1) := by
    have : 0 ≤ X.toReal := ENNReal.toReal_nonneg
    rw [RR, lift_of _ _ h, Rt]; field_simp; ring
  have p (X : ℝ≥0∞) : 0 < 1/(X.toReal+1) := by have : 0 ≤ X.toReal := ENNReal.toReal_nonneg; positivity
  intro X Y e
  by_cases h : X = ∞ <;> by_cases h' : Y = ∞
  · rw [h, h']
  · rw [s h', h, RR, lift_top] at e; linarith [p Y]
  · rw [s h, h', RR, lift_top] at e; linarith [p X]
  · rw [s h, s h'] at e
    have e : 1/(X.toReal+1) = 1/(Y.toReal+1) := by linarith
    rw [one_div, one_div, inv_inj] at e
    exact (ENNReal.toReal_eq_toReal_iff' h h').1 (by linarith)

/-- **Uniqueness.** The means of X/(X+t) for all t > 0, with the mass, determine a measure on [0,∞]. -/
theorem ext_RR (h : ∀ t > 0, ∫ X, RR t X ∂ρ = ∫ X, RR t X ∂ρ') (m : ρ univ = ρ' univ) : ρ = ρ' := by
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (𝕜 := ℝ) (A := alg) ?_ ?_
  · intro X Y ne
    refine ⟨_, ⟨_, ⟨th, ⟨Polynomial.X, fun X => by simp⟩, rfl⟩, rfl⟩, fun e => ne (RR_inj ?_)⟩
    have e : 1 - RR 1 X = 1 - RR 1 Y := e
    linarith
  · rintro f ⟨P, hP⟩
    simp only [hP, Polynomial.eval_eq_sum_range]
    have i (ν : Measure ℝ≥0∞) [IsFiniteMeasure ν] (n : ℕ) : Integrable (fun X => P.coeff n * th X^n) ν :=
      (int_cont (th.continuous.pow n)).const_mul _
    rw [integral_finsetSum _ fun n _ => i ρ n, integral_finsetSum _ fun n _ => i ρ' n]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, integral_const_mul]
    exact congrArg _ (pow_eq h m n 1 one_pos)

/-- The average over an exponential scale. -/
theorem average (ht : 0 < t) (κ : ℝ) (X : ℝ≥0∞) :
    ∫ s, (RR (t*Real.exp (-(κ*s))) X - κ * DD (t*Real.exp (-(κ*s))) X) ∂expo = RR t X := by
  let u : ℝ → ℝ := fun s => t*Real.exp (-(κ*s))
  have u0 s : 0 < u s := by positivity
  have du s : HasDerivAt u (-κ * u s) s := by
    have : HasDerivAt (fun s => t*Real.exp (-(κ*s))) _ s :=
        ((((hasDerivAt_id s).const_mul κ).neg).exp).const_mul t
    refine this.congr_deriv ?_
    simp only [u, id_eq, Pi.neg_apply]; ring
  let f : ℝ → ℝ := fun s => -(Real.exp (-s) * RR (u s) X)
  have df s : HasDerivAt f (Real.exp (-s) * (RR (u s) X - κ * DD (u s) X)) s := by
    have a : HasDerivAt (fun s => -(Real.exp (-s) * RR (u s) X)) _ s :=
      ((hasDerivAt_id s).neg.exp.mul ((RR_deriv (u0 s) X).comp s (du s))).neg
    refine a.congr_deriv ?_
    have := (u0 s).ne'
    simp only [id_eq, Pi.neg_apply, Function.comp_apply]
    field_simp
    ring
  have bd s : |RR (u s) X - κ * DD (u s) X| ≤ 1 + |κ| := by
    obtain ⟨a, b⟩ := RR_mem (u0 s) X
    have d0 : |DD (u s) X| ≤ 1 := by rw [DD_eq (u0 s), abs_of_nonneg (mul_nonneg a (by linarith))]; nlinarith
    refine (abs_sub _ _).trans (add_le_add (by rwa [abs_of_nonneg a]) ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) d0
  have mf : Measurable fun s => Real.exp (-s) * (RR (u s) X - κ * DD (u s) X) := by
    have : (fun s => Real.exp (-s) * (RR (u s) X - κ * DD (u s) X)) = deriv f :=
        funext fun s => (df s).deriv.symm
    rw [this]; exact measurable_deriv f
  have ex : IntegrableOn (fun s : ℝ => Real.exp (-s) * (1+|κ|)) (Ioi 0) := by
    have := (expo_integrable (f := fun _ => 1+|κ|)).1 (integrable_const _)
    exact this
  have F := integral_Ioi_of_hasDerivAt_of_tendsto' (f := f) (a := 0) (m := 0) (fun s _ => df s)
    (ex.mono' mf.aestronglyMeasurable (.of_forall fun s => by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (bd s) (Real.exp_pos _).le)) ?_
  · rw [expo_integral]
    refine F.trans ?_
    simp [f, u]
  · refine squeeze_zero_norm (fun s => ?_) Real.tendsto_exp_neg_atTop_nhds_zero
    obtain ⟨a, b⟩ := RR_mem (u0 s) X
    simp only [f]
    rw [norm_neg, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg a]
    exact mul_le_of_le_one_right (Real.exp_pos _).le b

end SparseLaw.Slightly
