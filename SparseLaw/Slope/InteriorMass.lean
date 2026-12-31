module

public import SparseLaw.MessageLaw.Base
public import SparseLaw.Flow.ContinuousMean
public import SparseLaw.Flow.TriangleMean
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # A positive fraction of messages at every interior price

At one price near the circle a second moment gives positive mass above a
fixed threshold. The two-copy identity transfers this to a lower bound on
the radial tail. By the mean comparison this bound only improves as the
price decreases. Using the identity in reverse gives a positive fraction
throughout the disk, with no moment bound at the smaller price.
-/
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped NNReal
noncomputable section
namespace SparseLaw.Slope
open Flow Stationary Stationary.Tree
variable {d : ℝ≥0} {q r η h : ℝ}

/-- Common-width price monotonicity from the row comparison. -/
theorem regularized_mono (hd : 0 < (d:ℝ)) (hq : 0 < q) (hqr : q ≤ r) (he : 0 < η) :
    regularized d q η ≤ regularized d r η := by
  rcases hqr.eq_or_lt with rfl|h
  · exact le_rfl
  have hr := hq.trans h
  have e := integral_nonneg_of_ae ((comparison_lower
    (stationary_solution hd hr he) (stationary_solution hd hq he) he).mono fun _ a => a.1)
  rw [comparison_mean_eq hd hr hq he] at e
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left e (log_pos ((one_lt_div hq).mpr h)))

private lemma tail_lower (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) (hh : 0 < h)
    (m : h ≤ (poisson d).real {w | h < stationary d q η w}) :
    d*(h^2/(d+h^2)*h^2) ≤ 1-regularized d q η := by
  let x := stationary d q η
  let A := {w | h < x w}
  let c := h^2/(d+h^2)
  have hc : 0 ≤ c := by unfold c; positivity
  have S := stationary_solution hd hq he
  have ms : MeasurableSet A := measurableSet_lt measurable_const S.meas
  have e : c*h^2 ≤ ∫ z, occ d x z ∂edges d := by
    have mass : h^2 ≤ (edges d).real (A ×ˢ A) := by
      rw [measureReal_prod_prod, sq]
      exact mul_le_mul m m hh.le (hh.le.trans m)
    refine (mul_le_mul_of_nonneg_left mass hc).trans ?_
    rw [← integral_indicator_one (ms.prod ms), ← integral_const_mul]
    have I : Integrable ((A ×ˢ A).indicator (1 : Edge → ℝ)) (edges d) :=
      (integrable_const _).indicator (ms.prod ms)
    refine integral_mono_ae (I.const_mul c) S.occ_int ?_
    filter_upwards [S.occ_mem] with z hz
    change c * (A ×ˢ A).indicator (1 : Edge → ℝ) z ≤ occ d x z
    by_cases a : z ∈ A ×ˢ A
    · rw [indicator_of_mem a, Pi.one_apply, mul_one]
      have l : h < x z.1 := a.1
      have r : h < x z.2 := a.2
      change h^2/(d+h^2) ≤ x z.1*x z.2 / (d+x z.1*x z.2)
      have t := hh.trans l
      have u := hh.trans r
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : h^2 ≤ x z.1*x z.2 := by rw [sq]; exact mul_le_mul l.le r.le hh.le t.le
      linarith only [mul_le_mul_of_nonneg_left h2 hd.le]
    · rw [indicator_of_notMem a, mul_zero]
      exact hz.1
  have a : 0 ≤ monoMean d q η := integral_nonneg_of_ae ((S.monomer he).mono fun _ h => h.1)
  exact (mul_le_mul_of_nonneg_left e hd.le).trans (by
    unfold x
    linarith only [a, radial_balance hd hq he])

private lemma tail_upper (hd : 1 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) (he' : η ≤ 1)
    (hh : 0 < h) (h1 : h ≤ 1) :
    1-regularized d q η ≤ 2*h+(1+2*d)*(poisson d).real {w | h < stationary d q η w} := by
  let x := stationary d q η
  let A := {w | h < x w}
  have dp := zero_lt_one.trans hd
  have S := stationary_solution dp hq he
  have ms : MeasurableSet A := measurableSet_lt measurable_const S.meas
  have I : Integrable (A.indicator (1 : Env → ℝ)) (poisson d) := (integrable_const 1).indicator ms
  have mon : monoMean d q η ≤ h + (poisson d).real A := by
    have P := pack_preserving d
    have J := P.integrable_comp_of_integrable I
    have m := integral_mono_ae (unit_int (measurable_const.mul (measurable_full S.meas)) (S.monomer he))
      ((integrable_const h).add J) (by
        filter_upwards [S.eqn, S.monomer he] with w e b
        change η*full d q η x w ≤ h + A.indicator (1 : Env → ℝ) (pack w)
        by_cases k : pack w ∈ A
        · rw [indicator_of_mem k, Pi.one_apply]; exact b.2.trans (by linarith)
        · rw [indicator_of_notMem k, add_zero, ← e]
          exact (mul_le_mul_of_nonneg_left (le_of_not_gt k : x (pack w) ≤ h) he.le).trans
            (mul_le_of_le_one_left hh.le he'))
    have E : ∫ w, (A.indicator (1 : Env → ℝ) ∘ pack) w ∂roots d = (poisson d).real A := by
      rw [← integral_indicator_one ms, ← P.map_eq]
      exact (integral_map P.measurable.aemeasurable (by rw [P.map_eq]; exact I.1)).symm
    rw [integral_add' (integrable_const _) J, E] at m
    simpa [monoMean] using m
  let B := (A ×ˢ (univ : Set Env)) ∪ (univ ×ˢ A)
  have mb := (ms.prod (MeasurableSet.univ (α := Env))).union (MeasurableSet.univ.prod ms)
  have upper : (∫ z, occ d x z ∂edges d) ≤ h^2/d + 2*(poisson d).real A := by
    have J : Integrable (B.indicator (1 : Edge → ℝ)) (edges d) := (integrable_const 1).indicator mb
    have m := integral_mono_ae S.occ_int ((integrable_const (h^2/(d:ℝ))).add J) (by
      filter_upwards [S.occ_mem, Measure.quasiMeasurePreserving_fst.ae S.nn,
        Measure.quasiMeasurePreserving_snd.ae S.nn] with z hz l r
      change occ d x z ≤ h^2/(d:ℝ) + B.indicator (1 : Edge → ℝ) z
      by_cases k : z ∈ B
      · rw [indicator_of_mem k, Pi.one_apply]
        exact hz.2.le.trans (le_add_of_nonneg_left (by positivity))
      rw [indicator_of_notMem k, add_zero]
      have a : x z.1 ≤ h := le_of_not_gt fun e => k (.inl ⟨e,mem_univ _⟩)
      have b : x z.2 ≤ h := le_of_not_gt fun e => k (.inr ⟨mem_univ _,e⟩)
      unfold occ
      have p : 0 ≤ x z.1*x z.2 := mul_nonneg l r
      exact (div_le_div_of_nonneg_left p dp (le_add_of_nonneg_right p)).trans
        (div_le_div_of_nonneg_right (by rw [sq]; exact mul_le_mul a b r hh.le) dp.le))
    rw [integral_add' (integrable_const _) J, integral_indicator_one mb, integral_const,
      probReal_univ,one_smul] at m
    refine m.trans (add_le_add le_rfl ?_)
    unfold edges
    apply (measureReal_union_le _ _).trans
    rw [measureReal_prod_prod, measureReal_prod_prod,probReal_univ,one_mul,mul_one,two_mul]
  have o := mul_le_mul_of_nonneg_left upper dp.le
  rw [mul_add, mul_div_cancel₀ _ dp.ne'] at o
  change 1-regularized d q η ≤ 2*h+(1+2*d)*(poisson d).real A
  unfold x at o
  linarith only [radial_balance dp hq he, mon, o, mul_le_mul_of_nonneg_left h1 hh.le]

/-- There is no inverse-degree cutoff in this nondegeneracy estimate. -/
theorem sizable_interior (hd : 1 < (d:ℝ)) {u : ℝ} (hu : u < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ q ∈ Ioc (0:ℝ) u,
      c ≤ (poisson d).real {w | c < stationary d q η w} := by
  have dp := zero_lt_one.trans hd
  have r1 : 1/(d:ℝ) < 1 := (div_lt_one dp).mpr hd
  obtain ⟨r,hr,hr1⟩ := exists_between (max_lt hu r1)
  have ur := (le_max_left _ _).trans_lt hr
  have dr := (le_max_right _ _).trans_lt hr
  have r0 := (one_div_pos.mpr dp).trans dr
  obtain ⟨h,hh,H⟩ := MessageLaw.sizable hd dr r0 hr1
  let b := (d:ℝ)*(h^2/(d+h^2)*h^2)
  have bp : 0 < b := by unfold b; positivity
  let c := min 1 (b/(3+2*d))
  have cp : 0 < c := by unfold c; positivity
  refine ⟨c,cp,?_⟩
  filter_upwards [H,Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with v hv hv' q hq
  have low : b ≤ 1-regularized d q v := (tail_lower dp r0 hv'.1 hh (hv r ⟨le_rfl,le_rfl⟩)).trans
    (sub_le_sub_left (regularized_mono dp hq.1 (hq.2.trans ur.le) hv'.1) _)
  have high := low.trans (tail_upper hd hq.1 hv'.1 hv'.2 cp (min_le_left _ _))
  have size := (le_div_iff₀ (by positivity : (0:ℝ) < 3+2*d)).mp (show c ≤ _ from min_le_right _ _)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 1+2*d)
  linarith only [high,size]

end SparseLaw.Slope
