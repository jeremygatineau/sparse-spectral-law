module

public import SparseLaw.Slightly.Cross
public import SparseLaw.Slightly.SmallMoment
public import SparseLaw.Slightly.Unique
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The radial mean near d = 1

Along an approach to d = 1 with small enough η the radial mean satisfies ε⁻² E[UV/(q+UV)] → ∬ xy/(1+xy) dρ
dρ, where ρ is the limit of ε⁻¹ Law(X) (`Limit.radial`). By the size-bias identity E[UV/(q+UV)] is close to
E[XX'/(1+XX')] for two independent messages. This mean is an integral over r > 0 of a product of two means
over one message. After division by ε each of the two converges. With the moments of the orders γ and 2γ the
product is at most C r^(γ-1) for r ≤ 1 and C r^(-γ-1) for r ≥ 1, which is integrable. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace SparseLaw.Slightly
open Stationary

/-- The bound for the integrand. -/
private def env (C γ r : ℝ) : ℝ := if r ≤ 1 then C^2*r^(γ-1) else C^2*r^(-γ-1)

private lemma env_int {C γ : ℝ} (h : 0 < γ) : IntegrableOn (env C γ) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have i := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith : -1 < γ-1))
    exact (show IntegrableOn _ _ _ from i.const_mul (C^2)).congr_fun
        (fun r hr => (ite_eq_left hr.2).symm) measurableSet_Ioc
  · have i := integrableOn_Ioi_rpow_of_lt (by linarith : -γ-1 < -1) one_pos
    exact (show IntegrableOn _ _ _ from i.const_mul (C^2)).congr_fun
        (fun r (hr : 1 < r) => (ite_eq_right hr.not_ge).symm) measurableSet_Ioi

private lemma env_le {C γ r a b : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (_ : 0 ≤ a) (b0 : 0 ≤ b)
    (a1 : a ≤ r^(γ-1)*C) (a2 : a ≤ r^(2*γ-1)*C) (b1 : b ≤ r^(-γ)*C) (b2 : b ≤ r^(-(2*γ))*C) : a*b ≤
        env C γ r := by
  unfold env
  split_ifs with h
  · refine (mul_le_mul a2 b1 b0 (by positivity)).trans (le_of_eq ?_)
    rw [show γ-1 = (2*γ-1)+(-γ) by ring, Real.rpow_add hr]; ring
  · refine (mul_le_mul a1 b2 b0 (by positivity)).trans (le_of_eq ?_)
    rw [show -γ-1 = (γ-1)+(-(2*γ)) by ring, Real.rpow_add hr]; ring

/-- The test function x exp(-r x). -/
private lemma slo_test {r : ℝ} (hr : 0 < r) : Test (fun x => x*Real.exp (-(r*x))) 0 := by
  refine ⟨by fun_prop, ?_, 1, ?_⟩
  · have a : Tendsto (fun y : ℝ => r⁻¹ * (y^1 * Real.exp (-y))) atTop (𝓝 (r⁻¹*0)) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul _
    have b : Tendsto (fun x : ℝ => r*x) atTop atTop := tendsto_id.const_mul_atTop hr
    rw [mul_zero] at a
    refine (a.comp b).congr fun x => ?_
    simp only [Function.comp_apply, pow_one]
    field_simp
  · have c : Tendsto (fun x : ℝ => Real.exp (-(r*x))) (𝓝[>] 0) (𝓝 (Real.exp (-(r*0)))) :=
      ((by fun_prop : Continuous fun x : ℝ => Real.exp (-(r*x))).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [mul_zero, neg_zero, Real.exp_zero] at c
    refine c.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) => ?_)
    field_simp

/-- The exponent used for the moments. -/
def gam (x : ℝ) : ℝ := 1/(20*(4*x+1))

lemma gam_pos {x : ℝ} (hx : 0 < x) : 0 < gam x := by unfold gam; positivity

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} {p : ∀ k, Inputs (Ω k)}
  {d : ℕ → ℝ≥0} {q ε η : ℕ → ℝ} {c x : ℝ} {ρ ν : Measure ℝ≥0∞}

/-- The same two moment bounds control Laplace integrals and small coordinates. -/
lemma Limit.two_powers (A : Approach μ p d q ε η x) (hx : 0 < x) (L : Limit μ (fun k => (p k).X (q k)) ε ρ)
    (hρ : ρ = ENNReal.ofReal 2 • ν) (F : Fixed c ν) (tiny : ∀ᶠ k in atTop, η k^gam x ≤ (ε k)^2) :
    ∃ C ≥ (0:ℝ), ∀ᶠ k in atTop,
      (Integrable (fun i => (p k).X (q k) i^gam x) (μ k) ∧
        (ε k)⁻¹ * ∫ i, (p k).X (q k) i^gam x ∂μ k ≤ C) ∧
      (Integrable (fun i => (p k).X (q k) i^(2*gam x)) (μ k) ∧
        (ε k)⁻¹ * ∫ i, (p k).X (q k) i^(2*gam x) ∂μ k ≤ C) := by
  have g0 := gam_pos hx
  have g2 : 2*gam x*(4*x+1) = 1/10 := by unfold gam; field_simp; norm_num
  have g3 : 2*gam x ≤ 1/2 := by nlinarith
  have tiny2 : ∀ᶠ k in atTop, η k^(2*gam x) ≤ (ε k)^2 := by
    filter_upwards [tiny, A.eps_lim.eventually (gt_mem_nhds one_pos)] with k h e1
    have e0 := A.eps k
    have : 0 ≤ η k^gam x := Real.rpow_nonneg (A.eta k).le _
    rw [mul_comm, Real.rpow_mul (A.eta k).le, Real.rpow_two]
    have : (ε k)^2 ≤ 1 := by nlinarith
    nlinarith
  obtain ⟨C1, H1⟩ := L.moment A hx hρ F g0 (by linarith) (by nlinarith) tiny
  obtain ⟨C2, H2⟩ := L.moment A hx hρ F (by linarith : 0 < 2*gam x) g3 g2.le tiny2
  set C := max (max C1 C2) 0
  refine ⟨C,le_max_right ..,?_⟩
  filter_upwards [H1,H2] with k ⟨i1,h1⟩ ⟨i2,h2⟩
  exact ⟨⟨i1,h1.trans ((le_max_left _ _).trans (le_max_left _ _))⟩,
    ⟨i2,h2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩⟩

/-- Two independent messages. -/
lemma Limit.product (A : Approach μ p d q ε η x) (hx : 0 < x) (L : Limit μ (fun k => (p k).X (q k)) ε ρ)
    (hρ : ρ = ENNReal.ofReal 2 • ν) (F : Fixed c ν) (tiny : ∀ᶠ k in atTop, η k^gam x ≤ (ε k)^2) :
    Tendsto (fun k => ((ε k)^2)⁻¹ * ∫ z,
        (p k).X (q k) z.1*(p k).X (q k) z.2/(1+(p k).X (q k) z.1*(p k).X (q k) z.2) ∂(μ k).prod (μ k))
      atTop (𝓝 (∫ z, fl z.1 z.2 ∂ρ.prod ρ)) := by
  have g0 := gam_pos hx
  have g2 : 2*gam x*(4*x+1) = 1/10 := by unfold gam; field_simp; norm_num
  have g3 : 2*gam x ≤ 1/2 := by nlinarith
  obtain ⟨C,C0,H⟩ := L.two_powers A hx hρ F tiny
  have := L.fin
  have := F.prob
  -- the limit in the same form
  have aeρ : ∀ᵐ X ∂ρ, X ≠ 0 ∧ X ≠ ∞ := by rw [hρ]; exact Measure.ae_smul_measure F.tame.ne _
  have R := cross_fubini (m := ρ) (X := ENNReal.toReal) ENNReal.measurable_toReal.aemeasurable
    (aeρ.mono fun X h => ENNReal.toReal_pos h.1 h.2)
  change _ = ∫ z, fl z.1 z.2 ∂ρ.prod ρ at R
  rw [← R]
  have T : Tendsto (fun k => ∫ r in Ioi 0,
      ((ε k)⁻¹ * slo (μ k) ((p k).X (q k)) r) * ((ε k)⁻¹ * phi (μ k) ((p k).X (q k)) r)) atTop
      (𝓝 (∫ r in Ioi 0, slo ρ ENNReal.toReal r * phi ρ ENNReal.toReal r)) := by
    refine tendsto_integral_filter_of_dominated_convergence (env C (gam x)) (.of_forall fun k => ?_) ?_
        (env_int g0) ?_
    · have := A.prob k
      have mX := (A.meas k)
      have m1 : AEMeasurable (fun w : ℝ × Ω k => (p k).X (q k) w.2)
          ((volume.restrict (Ioi (0:ℝ))).prod (μ k)) :=
        mX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have m2 : AEMeasurable (fun w : ℝ × Ω k => (p k).X (q k) w.2 * Real.exp (-(w.1*(p k).X (q k) w.2)))
          ((volume.restrict (Ioi (0:ℝ))).prod (μ k)) :=
        m1.mul (measurable_fst.aemeasurable.mul m1).neg.exp
      exact (m2.aestronglyMeasurable.integral_prod_right'.const_mul _).mul
          ((phi_meas mX).const_mul _).aestronglyMeasurable
    · filter_upwards [H, A.q_lim.eventually (lt_mem_nhds one_pos)] with k ⟨⟨i1,h1⟩,⟨i2,h2⟩⟩ q0
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      have e0 := A.eps k
      have P := A.pos q0
      obtain ⟨s0, s1⟩ := slo_le P g0 (by linarith) hr i1
      obtain ⟨-, s2⟩ := slo_le P (by linarith : 0 < 2*gam x) (by linarith) hr i2
      obtain ⟨t0, t1⟩ := phi_moment P g0 (by linarith) hr i1
      obtain ⟨-, t2⟩ := phi_moment P (by linarith : 0 < 2*gam x) (by linarith) hr i2
      have up {a b M : ℝ} (hb : 0 ≤ b) (h : a ≤ b*M) (hM : (ε k)⁻¹*M ≤ C) : (ε k)⁻¹*a ≤ b*C := by
        have := mul_le_mul_of_nonneg_left h (inv_nonneg.2 e0.le)
        have := mul_le_mul_of_nonneg_left hM hb
        linarith
      have a0 := mul_nonneg (inv_nonneg.2 e0.le) s0
      have b0 := mul_nonneg (inv_nonneg.2 e0.le) t0
      rw [Real.norm_of_nonneg (mul_nonneg a0 b0)]
      exact env_le hr C0 a0 b0 (up (by positivity) s1 h1) (up (by positivity) s2 h2)
          (up (by positivity) t1 h1)
        (up (by positivity) t2 h2)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      have a := L.conv _ _ (slo_test hr)
      have b := A.lim_f L.conv hr
      have ea : ∫ y, lift (fun x => x*Real.exp (-(r*x))) 0 y ∂ρ = slo ρ ENNReal.toReal r :=
        integral_congr_ae (aeρ.mono fun X h => lift_of _ _ h.2)
      have eb : Be ρ r = phi ρ ENNReal.toReal r := integral_congr_ae (aeρ.mono fun X h => by
        rw [lift_of _ _ h.2, Pt, ite_eq_right (ENNReal.toReal_pos h.1 h.2).ne'])
      rw [ea] at a
      rw [eb] at b
      exact a.mul b
  refine T.congr' ?_
  filter_upwards [A.q_lim.eventually (lt_mem_nhds one_pos)] with k q0
  have := A.prob k
  rw [← cross_fubini (A.meas k) (A.pos q0), ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun r => by simp only [sq, mul_inv]; ring)

/-- **The radial mean near d = 1.** -/
theorem Limit.radial (A : Approach μ p d q ε η x) (hx : 0 < x) (L : Limit μ (fun k => (p k).X (q k)) ε ρ)
    (hρ : ρ = ENNReal.ofReal 2 • ν) (F : Fixed c ν) (tiny : ∀ᶠ k in atTop, η k^gam x ≤ (ε k)^2) :
    Tendsto (fun k => ((ε k)^2)⁻¹ * ∫ i, (p k).R (q k) i ∂μ k) atTop (𝓝 (∫ z, fl z.1 z.2 ∂ρ.prod ρ)) := by
  have g0 := gam_pos hx
  have g2 : 2*gam x*(4*x+1) = 1/10 := by unfold gam; field_simp; norm_num
  have g3 : 2*gam x ≤ 1/2 := by nlinarith
  obtain ⟨C, H⟩ := L.moment A hx hρ F g0 (by linarith) (by nlinarith) tiny
  have T := L.product A hx hρ F tiny
  have up := (A.d_lim.mul T).add (A.eps_lim.const_mul C)
  rw [one_mul, mul_zero, add_zero] at up
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' T up ?_ ?_
  all_goals
    filter_upwards [H, tiny, A.q_lim.eventually (lt_mem_nhds one_pos)] with k ⟨iX, hC⟩ t q0
    have := A.prob k
    have e0 := A.eps k
    have n0 := A.eta k
    have d1 : 1 ≤ (d k:ℝ) := by rw [A.deg]; linarith
    have d0 : 0 < (d k:ℝ) := by linarith
    have mX := A.meas k
    have P := A.pos q0
    have m2 : AEMeasurable (Prod.map ((p k).X (q k)) ((p k).X (q k))) ((μ k).prod (μ k)) :=
      (mX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
          (mX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have e := radial_cross (A.law k) d0 q0 n0
    have mG : Measurable fun z : ℝ × ℝ => z.1*z.2/(1 + z.1*z.2/(d k:ℝ)) := by fun_prop
    have mH : Measurable fun z : ℝ × ℝ => z.1*z.2/(1 + z.1*z.2) := by fun_prop
    rw [Measure.map_prod_map_of_aemeasurable _ _ mX mX, integral_map m2 mG.aestronglyMeasurable] at e
    simp only [Prod.map_fst, Prod.map_snd] at e
    have pp : ∀ᵐ z ∂(μ k).prod (μ k), 0 < (p k).X (q k) z.1*(p k).X (q k) z.2 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae P,
          Measure.quasiMeasurePreserving_snd.ae P] with z a b using mul_pos a b
    have iG : Integrable
        (fun z : Ω k × Ω k => (p k).X (q k) z.1*(p k).X (q k) z.2/(1 +
        (p k).X (q k) z.1*(p k).X (q k) z.2/(d k:ℝ))) ((μ k).prod (μ k)) := by
      refine .of_bound (mG.comp_aemeasurable m2).aestronglyMeasurable (d k:ℝ) (pp.mono fun z h => ?_)
      rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity), mul_add, mul_div_cancel₀ _ d0.ne']
      linarith
    have iH : Integrable
        (fun z : Ω k × Ω k => (p k).X (q k) z.1*(p k).X (q k) z.2/(1 + (p k).X (q k) z.1*(p k).X (q k) z.2))
        ((μ k).prod (μ k)) := by
      refine .of_bound (mH.comp_aemeasurable m2).aestronglyMeasurable 1 (pp.mono fun z h => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    have m0 : 0 ≤ ∫ i, (p k).X (q k) i ∂μ k := integral_nonneg_of_ae (A.nonneg k)
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [e]
    refine (integral_mono_ae iH iG (pp.mono fun z h => ?_)).trans (le_add_of_nonneg_left (by positivity))
    change _/_ ≤ _/_
    gcongr
    exact div_le_self h.le d1
  · have b1 : ∫ z, (p k).X (q k) z.1*(p k).X
      (q k) z.2/(1 + (p k).X (q k) z.1*(p k).X (q k) z.2/(d k:ℝ)) ∂(μ k).prod (μ k) ≤
        d k * ∫ z, (p k).X (q k) z.1*(p k).X (q k) z.2/(1 + (p k).X (q k) z.1*(p k).X (q k) z.2) ∂(μ k).prod
            (μ k) := by
      rw [← integral_const_mul]
      refine integral_mono_ae iG (iH.const_mul _) (pp.mono fun z h => ?_)
      change _/_ ≤ (d k:ℝ)*(_/_)
      generalize (p k).X (q k) z.1*(p k).X (q k) z.2 = w at h ⊢
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (d k:ℝ)*w*(1 + w/d k) = d k*w + w*w := by field_simp
      nlinarith
    have b2 : η k * ∫ i, (p k).X (q k) i ∂μ k ≤ η k^gam x * ∫ i, (p k).X (q k) i^gam x ∂μ k := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_mono_ae ((by simpa using (A.law k).power q0 n0 1 : Integrable _ _).const_mul _)
          (iX.const_mul _) ?_
      filter_upwards [P, (A.law k).bounded q0 n0] with i x0 x1
      change η k * (p k).X (q k) i ≤ η k^gam x*(p k).X (q k) i^gam x
      rw [← Real.mul_rpow n0.le x0.le]
      have y1 : η k*(p k).X (q k) i ≤ 1 := by rw [le_div_iff₀ n0] at x1; linarith
      calc η k*(p k).X (q k) i = (η k*(p k).X (q k) i)^(1:ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (mul_pos n0 x0) y1 (by linarith)
    have b3 : ∫ i, (p k).X (q k) i^gam x ∂μ k ≤ C*ε k := by rwa [← div_eq_inv_mul, div_le_iff₀ e0] at hC
    have b4 : 0 ≤ ∫ i, (p k).X (q k) i^gam x ∂μ k :=
        integral_nonneg_of_ae (P.mono fun i hi => Real.rpow_nonneg (le_of_lt hi) _)
    have b5 : η k * ∫ i, (p k).X (q k) i ∂μ k ≤ (ε k)^2*(C*ε k) :=
        b2.trans (mul_le_mul t b3 b4 (by positivity))
    rw [e, mul_add]
    have c1 := mul_le_mul_of_nonneg_left b5 (by positivity : 0 ≤ ((ε k)^2)⁻¹)
    have c2 := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ ((ε k)^2)⁻¹)
    rw [inv_mul_cancel_left₀ (by positivity)] at c1
    rw [mul_left_comm] at c2
    linarith only [c1, c2]

end SparseLaw.Slightly
