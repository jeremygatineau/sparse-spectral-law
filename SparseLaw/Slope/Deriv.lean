module

public import SparseLaw.Slope.Control

@[expose] public section


/-! # Derivatives from uniform control of radial secants -/
noncomputable section
namespace SparseLaw.Slope
open Filter Topology
open scoped NNReal

variable {d : ℝ≥0} {l u v₀ c C α : ℝ} {F : ℝ → ℝ}

private lemma smallScale {K : ℝ} (hK : 0 < K) (ha : 0 < α) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ K * δ^α < ε := by
  have h : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hp := h.rpow_const (Or.inr ha.le)
  rw [Real.zero_rpow ha.ne'] at hp
  obtain ⟨δ, hδ, hb⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
    (hp.eventually_lt_const (div_pos he hK))).exists
  exact ⟨δ, hδ.1, hδ.2, (lt_div_iff₀' hK).mp hb⟩

private lemma nearPrice {q a : ℝ} (hq : q ∈ Set.Ioo l u) (ha : 0 < a) :
    ∀ᶠ t in 𝓝[≠] q, t ∈ Set.Icc l u ∧ t ≠ q ∧ |t-q| ≤ a := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hq.1 hq.2),
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds q ha)] with t ht hn hb
  exact ⟨Set.Ioo_subset_Icc_self ht, hn, (show |t-q| < a by
    simpa [Metric.mem_ball, Real.dist_eq] using hb).le⟩

variable (H : Control d l u v₀ c C α) (hv : 0 < v₀) (hc : 0 < c) (hC : 0 < C)
  (ha : 0 < α)
  (lim : ∀ q ∈ Set.Icc l u, Tendsto (Stationary.regularized d q) (𝓝[>] (0:ℝ)) (𝓝 (F q)))

include lim in
private lemma radialLimit {q t : ℝ} (hq : q ∈ Set.Icc l u) (ht : t ∈ Set.Icc l u) :
    Tendsto (radialSec d q t) (𝓝[>] (0:ℝ)) (𝓝 (slope F q t)) := by
  rw [slope_def_field]
  exact ((lim t ht).sub (lim q hq)).div_const _

include H hv hc hC ha lim

theorem Control.hasDerivAt {q : ℝ} (hq : q ∈ Set.Ioo l u) :
    HasDerivAt F (deriv F q) q := by
  have h : Cauchy (map (slope F q) (𝓝[≠] q)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε he => ?_⟩
    obtain ⟨δ, hδ, hd, hε⟩ := smallScale hC ha he
    have hp := mul_pos hc hδ
    refine ⟨_, image_mem_map (nearPrice hq hp), ?_⟩
    rintro _ ⟨t, ⟨ht, nt, bt⟩, rfl⟩ _ ⟨r, ⟨hr, nr, br⟩, rfl⟩
    have hq' := Set.Ioo_subset_Icc_self hq
    rw [Real.dist_eq]
    apply lt_of_le_of_lt _ hε
    apply le_of_tendsto ((radialLimit lim hq' ht).sub (radialLimit lim hq' hr)).abs
    filter_upwards [Ioc_mem_nhdsGT hv] with v hv'
    exact H hδ hd hq' ht hr hv' hv' nt nr bt br (by simpa using hp.le)
  obtain ⟨L, hL⟩ := CompleteSpace.complete h
  have hD : HasDerivAt F L q := hasDerivAt_iff_tendsto_slope.mpr hL
  exact hD.differentiableAt.hasDerivAt

theorem Control.approx {q : ℝ} (hq : q ∈ Set.Ioo l u)
    {δ t v : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (ht : t ∈ Set.Icc l u) (ne : t ≠ q)
    (hp : v ∈ Set.Ioc 0 v₀) (h₁ : |t-q| ≤ c*δ) (h₂ : v ≤ c*δ) :
    |radialSec d q t v - deriv F q| ≤ C*δ^α := by
  have hs := hasDerivAt_iff_tendsto_slope.mp (H.hasDerivAt hv hc hC ha lim hq)
  apply le_of_tendsto (hs.const_sub (radialSec d q t v)).abs
  filter_upwards [nearPrice hq (mul_pos hc hδ)] with r hr
  have hq' := Set.Ioo_subset_Icc_self hq
  apply le_of_tendsto ((radialLimit lim hq' hr.1).const_sub (radialSec d q t v)).abs
  filter_upwards [Ioc_mem_nhdsGT hp.1] with w hw
  apply H hδ hd hq' ht hr.1 hp ⟨hw.1, hw.2.trans hp.2⟩ ne hr.2.1 h₁ hr.2.2
  rw [abs_of_nonneg (sub_nonneg.mpr hw.2)]
  exact (sub_le_self v hw.1.le).trans h₂

theorem Control.holder {q : ℝ} (hq : q ∈ Set.Ioo l u)
    {δ t : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (ht : t ∈ Set.Ioo l u) (h₁ : |t-q| ≤ c*δ) :
    |deriv F t - deriv F q| ≤ 2*C*δ^α := by
  by_cases ne : t = q
  · rw [ne, sub_self, abs_zero]
    positivity
  let v := min v₀ (c*δ)
  have hp : v ∈ Set.Ioc 0 v₀ := ⟨lt_min hv (mul_pos hc hδ), min_le_left _ _⟩
  have hv' : v ≤ c*δ := min_le_right _ _
  have a := H.approx hv hc hC ha lim hq hδ hd (Set.Ioo_subset_Icc_self ht) ne hp h₁ hv'
  have b := H.approx hv hc hC ha lim ht hδ hd (Set.Ioo_subset_Icc_self hq) (Ne.symm ne) hp
    (by rwa [abs_sub_comm]) hv'
  have symm : radialSec d t q v = radialSec d q t v := by
    simpa only [slope_def_field, radialSec, sec] using
      slope_comm (fun p => Stationary.regularized d p v) t q
  rw [symm, abs_sub_comm] at b
  exact (abs_sub_le _ (radialSec d q t v) _).trans ((add_le_add b a).trans_eq (by ring))

theorem Control.continuousOn : ContinuousOn (deriv F) (Set.Ioo l u) := by
  intro q hq
  apply Metric.continuousWithinAt_iff.mpr
  intro ε he
  obtain ⟨δ, hδ, hd, hε⟩ := smallScale (mul_pos zero_lt_two hC) ha he
  refine ⟨c*δ, mul_pos hc hδ, ?_⟩
  intro t ht h
  rw [Real.dist_eq] at h ⊢
  exact (H.holder hv hc hC ha lim hq hδ hd ht h.le).trans_lt hε

end SparseLaw.Slope
