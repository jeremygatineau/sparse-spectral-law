module

public import SparseLaw.Slope.Labels
public import SparseLaw.Slope.Isolation

@[expose] public section


/-! # Isolation in the weak topology of the full stationary laws -/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Stationary LogInsert
variable {d : ℝ≥0} {q s : ℝ} {a z : RealLaw}

lemma same_atom (hd : 1 < (d:ℝ)) (hq : 0 < q) (F : Fixed d q 0 a.law)
    (H : Split s a z) : s = 1-chi d := by
  have e := H.atom.symm.trans (atom hd hq F (Segment.nz H))
  apply_fun ENNReal.toReal at e
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr H.le),
      ENNReal.toReal_ofReal (show 0 ≤ chi d from measureReal_nonneg)] at e
  linarith

lemma live_exists (hd : 1 < (d:ℝ)) (hq : 0 < q) (F : Fixed d q 0 a.law)
    (nz : a.law ≠ Measure.dirac 0) : ∃ z, Split (1-chi d) a z := by
  obtain ⟨s,z,H⟩ := split_exists F.nonneg nz
  rw [← same_atom hd hq F H]
  exact ⟨z,H⟩

lemma varying_live_limit {r : ℕ → ℝ} {m y : ℕ → RealLaw}
    (H : Split s a z) (G : ∀ n, Split (r n) (m n) (y n))
    (S : Tendsto r atTop (𝓝 s)) (L : Tendsto (fun n => pm (m n)) atTop (𝓝 (pm a))) :
    Tendsto (fun n => pm (y n)) atTop (𝓝 (pm z)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at L ⊢
  intro f
  have e {s : ℝ} {a z : RealLaw} (h : Split s a z) :
      (∫ x, f x ∂(pm a : Measure ℝ)) = (1-s)*f 0 + s*∫ x, f x ∂(pm z : Measure ℝ) :=
    Segment.split_test h f.continuous.measurable (K := ‖f‖) fun _ => f.norm_coe_le_norm _
  have i := ((L f).sub ((S.const_sub 1).mul_const (f 0))).div S H.pos.ne'
  rw [e H,add_sub_cancel_left,mul_div_cancel_left₀ _ H.pos.ne'] at i
  refine i.congr fun n => ?_
  simp only [Pi.div_apply]
  rw [e (G n),add_sub_cancel_left,mul_div_cancel_left₀ _ (G n).pos.ne']

lemma live_limit {m y : ℕ → RealLaw} (H : Split s a z) (G : ∀ n, Split s (m n) (y n))
    (L : Tendsto (fun n => pm (m n)) atTop (𝓝 (pm a))) :
    Tendsto (fun n => pm (y n)) atTop (𝓝 (pm z)) :=
  varying_live_limit H G tendsto_const_nhds L

lemma log_limit {y : ℕ → RealLaw} (h : ∀ᵐ x ∂z.law, 0 < x)
    (L : Tendsto (fun n => pm (y n)) atTop (𝓝 (pm z))) :
    Tendsto (fun n => logLaw (y n)) atTop (𝓝 (logLaw z)) := by
  refine tendsto_of_forall_isClosed_limsup_le' fun F hF => ?_
  let S := log ⁻¹' F
  have E : closure S =ᵐ[z.law] S := by
    filter_upwards [h] with x hx
    refine ⟨fun j => ?_,fun j => subset_closure (s := S) j⟩
    obtain ⟨w,h,L⟩ := mem_closure_iff_seq_limit.mp j
    exact hF.mem_of_tendsto ((continuousAt_log hx.ne').tendsto.comp L) (.of_forall h)
  have m (u : RealLaw) : (logLaw u : Measure ℝ) F = u.law S :=
    Measure.map_apply measurable_log hF.measurableSet
  simp only [m]
  rw [← measure_congr E]
  exact (limsup_le_limsup (.of_forall fun _ => measure_mono subset_closure)).trans
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto L isClosed_closure)

def Candidate (d : ℝ≥0) (q : ℝ) (a : RealLaw) :=
  Fixed d q 0 a.law ∧ a.law ≠ Measure.dirac 0

theorem isolated (hd : 1 < (d:ℝ)) (hq : 0 < q) (F : Candidate d q a) :
    ∀ᶠ μ : ProbabilityMeasure ℝ in 𝓝 (pm a),
      ∀ c : RealLaw, pm c = μ → Candidate d q c → μ = pm a := by
  obtain ⟨z,H⟩ := live_exists hd hq F.1 F.2
  let b : Base := ⟨d,q,a,hd,hq,F.1,F.2⟩
  obtain ⟨U,u,V,v,D⟩ := b.isolated H
  by_contra! bad
  let S := {μ : ProbabilityMeasure ℝ | ∃ c : RealLaw, pm c = μ ∧ Candidate d q c ∧ μ ≠ pm a}
  obtain ⟨ν,A,L⟩ := mem_closure_iff_seq_limit.mp
    (show pm a ∈ closure S from mem_closure_iff_frequently.mpr bad)
  change ∀ n, ∃ c, pm c = ν n ∧ Candidate d q c ∧ ν n ≠ pm a at A
  choose c h using A
  choose y G using fun n => live_exists hd hq (h n).2.1.1 (h n).2.1.2
  have g := log_limit H.active (live_limit H G (L.congr fun n => (h n).1.symm))
  obtain ⟨n,j⟩ := (g.eventually u).exists
  have e := D (G n) H j (mem_of_mem_nhds u) hq (mem_of_mem_nhds v) (h n).2.1.1 F.1
  exact (h n).2.2 ((h n).1.symm.trans (congrArg pm e))

end SparseLaw.Slope.Survival
