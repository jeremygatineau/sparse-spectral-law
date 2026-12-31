module

public import SparseLaw.Slope.Selection

@[expose] public section


/-! # The zero atom and the survival label at fixed degree -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Stationary Stationary.Tree AmplitudeEdge
variable {d : ℝ≥0} {q l u : ℝ} {a : RealLaw}

def extinct (d : ℝ≥0) := {w | amplitude d w = 0}
def chi (d : ℝ≥0) := (poisson d).real (extinct d)

theorem atom (hd : 1 < (d:ℝ)) (hq : 0 < q) (F : Fixed d q 0 a.law)
    (nz : a.law ≠ Measure.dirac 0) : a.law {0} = ENNReal.ofReal (chi d) := by
  obtain ⟨s,z,h⟩ := split_exists F.nonneg nz
  have dp := zero_lt_one.trans hd
  have E := (amplitude_limit hd).extinction_probability dp
  have r := h.survival F dp hq
  have e : 1-s = chi d := E.2.2.2 _ (by linarith [h.pos]) (by
    rw [show (d:ℝ)*(1-s-1) = -(d*s) by ring]
    linarith)
  rw [h.atom,e]

private lemma small (hd : 1 < (d:ℝ)) (hq : 0 < q) (F : Fixed d q 0 a.law)
    (nz : a.law ≠ Measure.dirac 0) {ε : ℝ} (he : 0 < ε) :
    ∃ t > 0, a.law (Icc 0 t) < ENNReal.ofReal (chi d + ε) := by
  let v (n : ℕ) := 1/((n:ℝ)+1)
  have p n : 0 < v n := by unfold v; positivity
  have U : ⋂ n, Icc 0 (v n) = {(0:ℝ)} := by
    ext x
    simp only [mem_iInter,mem_Icc,mem_singleton_iff]
    refine ⟨fun h => le_antisymm (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n => (h n).2)) (h 0).1, fun h n => h.symm ▸ ⟨le_rfl,(p n).le⟩⟩
  have t := tendsto_measure_iInter_atTop (μ := a.law) (s := fun n => Icc 0 (v n))
    (fun _ => measurableSet_Icc.nullMeasurableSet)
    (fun i j e => Icc_subset_Icc le_rfl (by unfold v; gcongr)) ⟨0,measure_ne_top _ _⟩
  rw [U,atom hd hq F nz] at t
  have nn : 0 ≤ chi d := measureReal_nonneg
  obtain ⟨n,e⟩ := (t.eventually (gt_mem_nhds
    ((ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos nn he)).mpr
      (lt_add_of_pos_right _ he)))).exists
  exact ⟨_,p n,e⟩

/-- Uniformly over an interior interval, small messages have at most the
extinction mass, up to any prescribed error. -/
theorem small_mass (hd : 1 < (d:ℝ)) (hl : 0 < l) (hu : u < 1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ b > 0, ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ q ∈ Icc l u,
      (physical d q η) (Icc 0 b) < ENNReal.ofReal (chi d + ε) := by
  by_contra! fail
  let r (n : ℕ) := 1/((n:ℝ)+1)
  have r0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have bad (n : ℕ) : ∃ η ∈ Ioo (0:ℝ) (r n), ∃ x ∈ Icc l u,
      ENNReal.ofReal (chi d + ε) ≤ physical d x η (Icc 0 (r n)) := by
    have rn : 0 < r n := by unfold r; positivity
    obtain ⟨v,hv,h⟩ := ((fail (r n) rn).and_eventually (Ioo_mem_nhdsGT rn)).exists
    exact ⟨v,h,hv⟩
  choose v hv p hp H using bad
  have V := squeeze_zero (fun n => (hv n).1.le) (fun n => (hv n).2.le) r0
  obtain ⟨q,hq,ψ,hψ,P⟩ := isCompact_Icc.tendsto_subseq hp
  obtain ⟨a,φ,hφ,M,F,nz⟩ := select hd ⟨hl.trans_le hq.1,hq.2.trans_lt hu⟩
    (p := p ∘ ψ) (fun n => hl.trans_le (hp _).1) P (v := v ∘ ψ)
    (fun n => (hv _).1) (V.comp hψ.tendsto_atTop)
  obtain ⟨t,tp,T⟩ := small hd (hl.trans_le hq.1) F nz he
  apply T.not_ge
  apply keep_closed isClosed_Icc M
  filter_upwards [((r0.comp hψ.tendsto_atTop).comp hφ.tendsto_atTop).eventually
    (gt_mem_nhds tp)] with n hn
  exact (H (ψ (φ n))).trans (measure_mono (Icc_subset_Icc le_rfl hn.le))

lemma measurable_extinct (hd : 1 < (d:ℝ)) : MeasurableSet (extinct d) :=
  measurableSet_eq_fun (amplitude_limit hd).meas measurable_const

/-- Extinct inputs are small at all prices above l, outside one set. -/
theorem extinct_small (hd : 1 < (d:ℝ)) (hl : 0 < l) {ε : ℝ} (he : 0 < ε) :
    ∃ K > 0, ∃ S : Set Env, MeasurableSet S ∧ (poisson d).real S < ε ∧
      ∀ q η, l ≤ q → 0 < η → ∀ᵐ w ∂poisson d, w ∈ extinct d → w ∉ S →
        stationary d q η w ≤ η*K := by
  obtain ⟨K,k,S,m,h,f⟩ := Flow.cover hd hl he
  refine ⟨K,k,S,m,h,fun q η hq he => ?_⟩
  filter_upwards [f q η hq he] with w hw z hs
  refine (hw hs).resolve_left fun l => ?_
  exact (one_div_pos.mpr k).not_ge (l.1.trans_eq z)

/-- Surviving inputs are bounded away from zero in probability uniformly
in price. The label is the original tree's survival event. -/
theorem active_lower (hd : 1 < (d:ℝ)) (hl : 0 < l) (hu : u < 1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ b > 0, ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ q ∈ Icc l u,
      (poisson d).real ((extinct d)ᶜ ∩ {w | stationary d q η w ≤ b}) < ε := by
  obtain ⟨b,bp,H⟩ := small_mass hd hl hu (half_pos he)
  obtain ⟨K,k,S,_,e,L⟩ := extinct_small hd hl (half_pos he)
  refine ⟨b,bp,?_⟩
  filter_upwards [H,Ioc_mem_nhdsGT (div_pos bp k)] with η h hv q hq
  obtain ⟨m,F,_⟩ := stationary_spec (zero_lt_one.trans hd) (hl.trans_le hq.1) hv.1
  let X := stationary d q η
  let A := (extinct d)ᶜ ∩ {w | X w ≤ b}
  have j : MeasurableSet A := (measurable_extinct hd).compl.inter (measurableSet_le m measurable_const)
  have dis : Disjoint (extinct d) A := disjoint_left.mpr fun _ hw hw' => hw'.1 hw
  have sub : extinct d ∪ A ≤ᵐ[poisson d] (X ⁻¹' Icc 0 b) ∪ S := by
    filter_upwards [L q η hq.1 hv.1,ae_of_ae_map m.aemeasurable F.nonneg] with w small nn hx
    by_cases t : w ∈ S
    · exact .inr t
    exact .inl ⟨nn,hx.elim (fun a => (small a t).trans ((le_div_iff₀ k).mp hv.2)) fun a => a.2⟩
  have c := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub))
  change (poisson d).real (extinct d ∪ A) ≤ (poisson d).real ((X ⁻¹' Icc 0 b) ∪ S) at c
  rw [measureReal_union dis j] at c
  have t : (poisson d).real (X ⁻¹' Icc 0 b) ≤ chi d + ε/2 := by
    have y := h q hq
    rw [physical,Measure.map_apply m measurableSet_Icc] at y
    exact ENNReal.toReal_le_of_le_ofReal (add_nonneg measureReal_nonneg (half_pos he).le) y.le
  change (poisson d).real A < ε
  unfold chi at t
  linarith only [c.trans (measureReal_union_le _ _),t,e]

/-- The active estimate with a prescribed trial t. The same b, B and K work
for every trial in a given compact interior interval. -/
theorem prescribed_trial (hd : 1 < (d:ℝ)) (hl : 0 < l) (hu : u < 1) (hu0 : 0 < u)
    {ε : ℝ} (he : 0 < ε) :
    ∃ b B K : ℝ, 0 < b ∧ 0 < B ∧ 0 < K ∧
      ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ t ∈ Icc l u,
      ∃ S : Set Env, MeasurableSet S ∧ (poisson d).real S < ε ∧
        ∀ q, l ≤ q → ∀ᵐ w ∂poisson d, w ∉ S →
          (w ∈ extinct d ∧ stationary d q η w ≤ η*K) ∨
          (w ∉ extinct d ∧ stationary d t η w ∈ Icc b B) := by
  have ep := div_pos he (show (0:ℝ) < 3 by norm_num)
  obtain ⟨b,bp,L⟩ := active_lower hd hl hu ep
  obtain ⟨B,Bp,H⟩ := MessageLaw.tight hd hl hu0 ep
  obtain ⟨K,k,S,m,e,F⟩ := extinct_small hd hl ep
  refine ⟨b,B,K,bp,Bp,k,?_⟩
  filter_upwards [L,H,self_mem_nhdsWithin] with η lo hi (hv : 0 < η) t ht
  have M := (stationary_spec (zero_lt_one.trans hd) (hl.trans_le ht.1) hv).1
  let A := (extinct d)ᶜ ∩ {w | stationary d t η w ≤ b}
  let C := {w | B < stationary d t η w}
  refine ⟨S ∪ A ∪ C, (m.union ((measurable_extinct hd).compl.inter
    (measurableSet_le M measurable_const))).union (measurableSet_lt measurable_const M),?_,?_⟩
  · have j := measureReal_union_le (μ := poisson d) S A
    exact (measureReal_union_le _ _).trans_lt (by
      have r : (poisson d).real A < ε/3 := lo t ht
      have p : (poisson d).real C ≤ ε/3 := hi t ht
      linarith only [r,p,j,e])
  intro q hq
  filter_upwards [F q η hq hv] with w hw h
  by_cases z : w ∈ extinct d
  · exact .inl ⟨z,hw z fun a => h (.inl (.inl a))⟩
  exact .inr ⟨z,le_of_not_gt fun a => h (.inl (.inr ⟨z,a.le⟩)),le_of_not_gt fun a => h (.inr a)⟩

end SparseLaw.Slope.Survival
