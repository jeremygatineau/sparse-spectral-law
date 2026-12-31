module

public import SparseLaw.Slope.MovingExtinction

@[expose] public section


/-! # Weak convergence on the original extinction event -/
open MeasureTheory Filter Topology Set Real
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival
open Stationary Stationary.Tree AmplitudeEdge
variable {d : ℝ≥0} {D : ℕ → ℝ≥0} {q p l η ε : ℝ}

lemma late (hd : 1 < (d:ℝ)) :
    Tendsto (fun k => (poisson d).real (empty d k)) atTop (𝓝 (chi d)) := by
  have E : (⋃ k, empty d k) =ᵐ[poisson d] extinct d := by
    filter_upwards [(amplitude_limit hd).extinction (zero_lt_one.trans hd)] with w h
    exact mem_iUnion.trans h.symm
  rw [chi,← measureReal_congr E]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop (zero_mono (zero_lt_one.trans hd)))

lemma oscillation (f : ℝ →ᵇ ℝ) (e : 0 < ε) :
    ∃ C ≥ (0:ℝ), ∀ t ≥ 0, ‖f t-f 0‖ ≤ ε + C*t := by
  obtain ⟨δ,j,k⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := 0)) ε e
  refine ⟨2*‖f‖/δ,by positivity,fun t h => ?_⟩
  rcases lt_or_ge t δ with a|a
  · have i := k (show dist t 0 < δ by simpa [Real.dist_eq,abs_of_nonneg h] using a)
    rw [dist_eq_norm] at i
    exact le_add_of_le_of_nonneg i.le (by positivity)
  refine le_add_of_nonneg_of_le e.le ((norm_sub_le _ _).trans ?_)
  have i : 2*‖f‖ ≤ 2*‖f‖/δ*t := by rw [div_mul_eq_mul_div,le_div_iff₀ j]; gcongr
  exact le_trans (by linarith [f.norm_coe_le_norm t,f.norm_coe_le_norm 0]) i

def error (d : ℝ≥0) (p η : ℝ) (f : ℝ →ᵇ ℝ) :=
  ∫ w in extinct d, f (stationary d p η w)-f 0 ∂poisson d

lemma error_le (hd : 1 < (d:ℝ)) (hl : 0 < l) (hp : l ≤ p) (he : 0 < η)
    (f : ℝ →ᵇ ℝ) (a : 0 < ε) {C : ℝ} (c : 0 ≤ C)
    (h : ∀ x ≥ 0, ‖f x - f 0‖ ≤ ε+C*x) (k : ℕ) :
    ‖error d p η f‖ ≤ ε+C*η*pref l k + 2*‖f‖*(chi d-(poisson d).real (empty d k)) := by
  have dp := zero_lt_one.trans hd
  have j := stationary_spec dp (hl.trans_le hp) he
  have m := measurable_extinct hd
  obtain ⟨I,N,B⟩ := prefix_mean dp hl k
  have i := (integrable_const (μ := poisson d) (1:ℝ)).indicator m
  have g := (integrable_const (μ := poisson d) (1:ℝ)).indicator (m_empty d k)
  have L := (integrable_const ε).add (I.const_mul (C*η))
  have R := (i.sub g).const_mul (2*‖f‖)
  rw [error,← integral_indicator m]
  refine (norm_integral_le_of_norm_le (L.add R) ?_).trans_eq ?_
  · filter_upwards [N,Flow.extinct_bound dp hl hp he k,
      ae_of_ae_map j.1.aemeasurable j.2.1.nonneg,(amplitude_limit hd).extinction dp] with w n e x u
    simp only [Pi.add_apply,Pi.sub_apply]
    by_cases y : w ∈ empty d k
    · have l := e y
      have z : w ∈ extinct d := u.mpr ⟨k,y⟩
      simp only [indicator_of_mem z,indicator_of_mem y,sub_self,mul_zero,add_zero]
      exact (h _ x).trans (by rw [mul_assoc]; gcongr)
    rw [indicator_of_notMem y]
    by_cases z : w ∈ extinct d
    · rw [indicator_of_mem z,indicator_of_mem z,sub_zero,mul_one]
      refine le_add_of_nonneg_of_le (by positivity) ((norm_sub_le _ _).trans ?_)
      linarith [f.norm_coe_le_norm (stationary d p η w),f.norm_coe_le_norm 0]
    rw [indicator_of_notMem z,indicator_of_notMem z,sub_zero,mul_zero,norm_zero]
    positivity
  rw [integral_add' L R,integral_add' (integrable_const _) (I.const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul,B,integral_const_mul,integral_sub' i g,
    integral_indicator_const _ m,integral_indicator_const _ (m_empty d k),smul_eq_mul,smul_eq_mul,mul_one,mul_one]
  rfl

theorem error_limit (hd : 1 < (d:ℝ)) (hD : ∀ n, 1 < (D n:ℝ))
    (L : Tendsto (fun n => (D n:ℝ)) atTop (𝓝 d)) {p v : ℕ → ℝ} (hq : 0 < q)
    (P : Tendsto p atTop (𝓝 q)) (hv : ∀ n, 0 < v n) (V : Tendsto v atTop (𝓝 0))
    (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => error (D n) (p n) (v n) f) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨C,c,H⟩ := oscillation f (half_pos e)
  have s : Tendsto (fun k => ε/2+2*‖f‖*(chi d-(poisson d).real (empty d k))) atTop
      (𝓝 (ε/2)) := by
    simpa using (((late hd).const_sub (chi d)).const_mul (2*‖f‖)).const_add (ε/2)
  obtain ⟨k,a⟩ := (s.eventually (gt_mem_nhds (half_lt_self e))).exists
  have t := ((((V.const_mul C).mul_const (pref (q/2) k)).const_add (ε/2)).add
    (((chi_limit hd hD L).sub (empty_limit hd hD L k)).const_mul (2*‖f‖)))
  simp only [mul_zero,zero_mul,add_zero] at t
  filter_upwards [P.eventually (lt_mem_nhds (half_lt_self hq)),
    t.eventually (gt_mem_nhds a)] with n j r
  rw [dist_zero_right]
  exact (error_le (hD n) (half_pos hq) j.le (hv n) f (half_pos e) c H k).trans_lt r

end SparseLaw.Slope.Survival
