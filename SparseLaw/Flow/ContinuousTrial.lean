module

public import SparseLaw.Flow.ContinuousExtinct
public import SparseLaw.Edge.CubicBalance
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! # A trial field at fixed price

The common-tree amplitude estimate supplies a fixed t below one. Outside
a small event, a message at the target price is either O(η), or its trial
counterpart stays between fixed strictly positive bounds. -/
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Flow
open Stationary Stationary.Tree AmplitudeEdge
variable {d : ℝ≥0} {l ε K : ℝ}

private lemma trial_approx (hd : 1 < (d:ℝ)) :
    TendstoInMeasure (poisson d) (amp d) edge (amplitude d) := by
  have T := ((stationary_sol hd).profile hd).weight (defect_scale hd)
  have L := (ENNReal.tendsto_ofReal (T.tendsto scale_zero 2)).congr'
    ((T.mem 2).mono fun _ h => ofReal_lpNorm h)
  rw [ENNReal.ofReal_zero] at L
  exact tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero L

private lemma trial_level (hd : 1 < (d:ℝ)) (hK : 0 < K) (hε : 0 < ε) :
    ∃ t a : ℝ, 0 < t ∧ t < 1 ∧ 0 < a ∧ ∀ᶠ η in 𝓝[>] (0:ℝ),
      a ≤ mean d t η ∧ mean d t η ≤ 1 ∧
      (poisson d).real {w | 1/K/2 ≤ ‖amp d (t,η) w-amplitude d w‖} < ε := by
  let C := 1/(1-1/(d:ℝ))+1
  have cp : 0 < C := add_pos (edge_coefficient_pos hd) one_pos
  have U := ((sizes hd).1.trans_tendsto scale_zero).eventually (gt_mem_nhds one_pos)
  have V := (joint_limits hd).1.eventually (gt_mem_nhds (show 1/(1-1/(d:ℝ)) < C by unfold C; linarith))
  have A := ((tendstoInMeasure_iff_measureReal_norm.mp (trial_approx hd)) (1/K/2)
    (by positivity)).eventually (gt_mem_nhds hε)
  have E := ((edge_pos.and (U.and (V.and A))).curry).filter_mono
    (nhdsWithin_le_nhds (a := (1:ℝ)) (s := Iio 1))
  obtain ⟨t,ht,H⟩ := ((show ∀ᶠ t in 𝓝[<] (1:ℝ), t < 1 from self_mem_nhdsWithin).and E).exists
  have tp : 0 < t := H.exists.choose_spec.1.1
  refine ⟨t,√((1-t)/C),tp,ht,sqrt_pos.mpr (div_pos (by linarith) cp),?_⟩
  filter_upwards [H] with η ⟨p,u,v,a⟩
  have mp := mean_pos (z := (t,η)) p (zero_lt_one.trans hd)
  change mean d t η ^ 2 < 1 at u
  change (η+(1-t)*mean d t η)/mean d t η ^ 3 < C at v
  have ep : 0 < η := p.2
  refine ⟨(Real.sqrt_le_iff.mpr ⟨mp.le,(div_le_iff₀ cp).mpr ?_⟩),by nlinarith,a⟩
  apply le_of_mul_le_mul_left _ mp
  linarith [(div_lt_iff₀ (pow_pos mp 3)).mp v]

/-- The trial price can be chosen strictly below one. -/
theorem trial_lt_one (hd : 1 < (d:ℝ)) (hl : 0 < l) (hε : 0 < ε) :
    ∃ t b B K : ℝ, 0 < t ∧ t < 1 ∧ 0 < b ∧ 0 < B ∧ 0 < K ∧
      ∀ᶠ η in 𝓝[>] (0:ℝ), ∃ s : Set Env, MeasurableSet s ∧ (poisson d).real s < ε ∧
        ∀ q, l ≤ q → ∀ᵐ w ∂poisson d, w ∉ s →
          stationary d t η w ∈ Icc b B ∨ stationary d q η w ≤ η*K := by
  obtain ⟨K,k,s,ms,hs,H⟩ := cover hd hl (half_pos hε)
  obtain ⟨t,a,tp,ht,ap,A⟩ := trial_level hd k (half_pos hε)
  refine ⟨t,1/K/2*a,K+1/K/2,K,tp,ht,by positivity,by positivity,k,?_⟩
  filter_upwards [A,self_mem_nhdsWithin] with η ⟨m,M,R⟩ (he : 0 < η)
  let r := {w | 1/K/2 ≤ ‖amp d (t,η) w-amplitude d w‖}
  have mr : MeasurableSet r := measurableSet_le measurable_const
    (((measurable_amp (zero_lt_one.trans hd) _).sub (amplitude_limit hd).meas).norm)
  refine ⟨s ∪ r,ms.union mr,(measureReal_union_le _ _).trans_lt ?_,?_⟩
  · change (poisson d).real r < ε/2 at R; linarith
  intro q hq
  filter_upwards [H q η hq he] with w h hw
  rcases h (fun z => hw (.inl z)) with ⟨i,j⟩ | v
  · left
    have P := ap.trans_le m
    have L : ‖amp d (t,η) w-amplitude d w‖ < 1/K/2 := lt_of_not_ge fun z => hw (.inr z)
    rw [amp_of_pos (show 0 < (t,η).1 ∧ 0 < (t,η).2 from ⟨tp,he⟩),Real.norm_eq_abs,abs_lt] at L
    change -_ < stationary d t η w / mean d t η - _ ∧ _ at L
    exact ⟨(mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 1/K/2)).trans
        ((le_div_iff₀ P).mp (by linarith [L.1])),
      ((div_le_iff₀ P).mp (show stationary d t η w / mean d t η ≤ K+1/K/2 by linarith [L.2])).trans
        (mul_le_of_le_one_right (by positivity) M)⟩
  exact Or.inr v

theorem trial (hd : 1 < (d:ℝ)) (hl : 0 < l) (hε : 0 < ε) :
    ∃ t b B K : ℝ, 0 < t ∧ 0 < b ∧ 0 < B ∧ 0 < K ∧
      ∀ᶠ η in 𝓝[>] (0:ℝ), ∃ s : Set Env, MeasurableSet s ∧ (poisson d).real s < ε ∧
        ∀ q, l ≤ q → ∀ᵐ w ∂poisson d, w ∉ s →
          stationary d t η w ∈ Icc b B ∨ stationary d q η w ≤ η*K := by
  obtain ⟨t,b,B,K,p,_,h⟩ := trial_lt_one hd hl hε
  exact ⟨t,b,B,K,p,h⟩

end SparseLaw.Flow
