module

public import SparseLaw.Flow.ContinuousMean
public import SparseLaw.Flow.ContinuousTrial
public import SparseLaw.Flow.AtomLimit

@[expose] public section


/-! # Uniform continuity at the continuity points

On a fixed positive compact interval choose a trial once per tolerance.
The comparison estimate forces the exceptional edge probability to be
small whenever the two log prices are close. Finally remove η. -/
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.Flow
open Stationary Stationary.Tree MatrixEdge SpectralEdge
variable {d : ℝ≥0} {l u t b B K δ q r : ℝ}

private lemma badPair_small (hd : 0 < (d:ℝ)) (hl : 0 < l) (hu : 0 < u)
    (ht : 0 < t) (hb : 0 < b) (hB : 0 < B) (hδ : 0 < δ) :
    ∃ ρ > 0, ∀ q r : ℝ, l ≤ r → r ≤ q → q ≤ u → |log q-log r| < ρ →
      ∀ᶠ η in 𝓝[>] (0:ℝ), (edges d).real (badPair d q r t η δ b B) < δ := by
  let p := (poissonMeasure d).real {1}
  let v := (poissonMeasure d).real {2}
  have hp : 0 < p := degree_mass_pos hd _
  have hv : 0 < v := degree_mass_pos hd _
  let m := p*(v*δ^2)
  have hm : 0 < m := by unfold m; positivity
  let L := |log l|+|log u|+|log t|+1
  have hL : 0 < L := by unfold L; positivity
  let C := (2*L)/(m/2)
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨ε,hε,H⟩ := badPair_bound hd hl hu ht hδ hb hB hC
  refine ⟨m/2*ε,by positivity,?_⟩
  intro q r hr hrq hq h
  have J {x : ℝ} (i : l ≤ x) (j : x ≤ u) : |log x-log t| ≤ L := by
    unfold L
    rw [abs_le]
    constructor <;> linarith [log_le_log hl i,log_le_log (hl.trans_le i) j,le_abs_self (log u),
      neg_le_abs (log l),neg_le_abs (log t),le_abs_self (log t),abs_nonneg (log u),abs_nonneg (log l)]
  have V : (|log q-log t|+|log r-log t|)/C ≤ m/2 := by
    rw [div_le_iff₀ hC,show m/2*C = 2*L from mul_div_cancel₀ _ (half_pos hm).ne']
    linarith [J (hr.trans hrq) hq,J hr (hrq.trans hq)]
  have h0 : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h2 := (h0.pow 2).const_mul (d:ℝ)
  simp only [zero_pow two_ne_zero,mul_zero] at h2
  filter_upwards [self_mem_nhdsWithin,h0.eventually (gt_mem_nhds one_pos),
    h2.eventually (gt_mem_nhds (show 0 < δ/4 by positivity))] with η he a c
  have U := H q r η (hr.trans hrq) hq (hl.trans_le hr) hrq he a.le c.le
  by_contra! e
  have N : m ≤ p*(v*(edges d).real (badPair d q r t η δ b B)^2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le e _) hv.le) hp.le
  linarith only [N.trans U,V,(div_lt_iff₀ hε).mpr h]

private lemma regular_pair (hd : 1 < (d:ℝ)) (hl : 0 < l) (hu : 0 < u) (hδ : 0 < δ) :
    ∃ ρ > 0, ∀ q r : ℝ, l ≤ r → r ≤ q → q ≤ u → |log q-log r| < ρ →
      ∀ᶠ η in 𝓝[>] (0:ℝ), regularized d q η - regularized d r η ≤ δ + d*(8*δ) := by
  have dp := zero_lt_one.trans hd
  obtain ⟨t,b,B,K,ht,hb,hB,hK,H⟩ := trial hd hl hδ
  obtain ⟨ρ,hρ,R⟩ := badPair_small dp hl hu ht hb hB hδ
  refine ⟨ρ,hρ,?_⟩
  intro q r hr hrq hq h
  have pr := hl.trans_le hr
  have pq := pr.trans_le hrq
  filter_upwards [R q r hr hrq hq h,H,self_mem_nhdsWithin,monoMean_small hd pq hδ,
    monoMean_small hd pr hδ,message_small hd pq hδ (show 0 < δ/4 by positivity),
    message_small hd pr hδ (show 0 < d*δ/K by positivity)]
    with η R ⟨s,ms,ps,S⟩ (he : 0 < η) mq mr X Y
  let x := stationary d q η
  let y := stationary d r η
  have A := stationary_solution dp pq he
  have C := stationary_solution dp pr he
  let sx := {w | δ/4 ≤ η*x w}
  let sy := {w | d*δ/K ≤ η*y w}
  let E := s ∪ (sx ∪ sy)
  have m : MeasurableSet E := ms.union ((measurableSet_le measurable_const
    (measurable_const.mul A.meas)).union (measurableSet_le measurable_const (measurable_const.mul C.meas)))
  have P : (poisson d).real E ≤ 3*δ := by
    refine (measureReal_union_le _ _).trans ((add_le_add_right (measureReal_union_le _ _) _).trans ?_)
    change (poisson d).real sx < δ at X
    change (poisson d).real sy < δ at Y
    linarith
  have T := stationary_solution dp ht he
  have G := occ_estimate A C T hδ hK m (by
    filter_upwards [S r hr] with w W e
    exact ⟨le_of_not_ge (fun k => e (.inr (.inl k))),le_of_not_ge (fun k => e (.inr (.inr k))),
      W (fun k => e (.inl k))⟩)
  unfold badPair at R
  have F : (∫ e, occ d y e ∂edges d) - (∫ e, occ d x e ∂edges d) ≤ 8*δ := by
    unfold x y
    linarith only [G,P,R]
  unfold x y at F
  linarith only [radial_balance dp pq he, radial_balance dp pr he,mq.1,mr.2,
    mul_le_mul_of_nonneg_left F dp.le]

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]

theorem continuity_pairs (hd : 1 < (d:ℝ)) (hw : ModelEdge.Weak d μ)
    (hl : 0 < l) (hu : 0 < u) (hδ : 0 < δ) :
    ∃ ρ > 0, ∀ q r : ℝ, l ≤ r → r ≤ q → q ≤ u → |log q-log r| < ρ →
      ContinuousAt (radial d μ) q → ContinuousAt (radial d μ) r →
      radial d μ q - radial d μ r < δ := by
  let a := δ/(2+8*(d:ℝ))
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨ρ,hρ,H⟩ := regular_pair hd hl hu ha
  refine ⟨ρ,hρ,?_⟩
  intro q r hr hrq hq h cq cr
  have L := (regularized_limit hd hw ((hl.trans_le hr).trans_le hrq) cq).sub
    (regularized_limit hd hw (hl.trans_le hr) cr)
  have e : a*(2+8*(d:ℝ)) = δ := div_mul_cancel₀ _ (by positivity)
  linarith [le_of_tendsto L (H q r hr hrq hq h)]

end SparseLaw.Flow
