module

public import SparseLaw.Flow.WidthOrder
public import SparseLaw.Flow.DuplicateBound
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # From diagonal discrepancy to edge discrepancy

The budget and insertion express the radial observable as one minus
d times the expected occupancy, up to the vanishing mean monomer.
We use the comparison to the all-diagonal flow also at prices above one. -/
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.Flow
open Stationary Stationary.Tree
variable {d : ℝ≥0} {q r t η ε δ K b B : ℝ} {x y z : Env → ℝ}

def monoMean (d : ℝ≥0) (q η : ℝ) :=
  ∫ w, η * full d q η (stationary d q η) w ∂roots d

lemma Solution.occ_int (S : Solution d q η x) : Integrable (occ d x) (edges d) :=
  unit_int (measurable_occ S.meas) (S.occ_mem.mono fun _ h => ⟨h.1,h.2.le⟩)

lemma radial_balance (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) :
    regularized d q η + monoMean d q η + d*(∫ e, occ d (stationary d q η) e ∂edges d) = 1 := by
  have S := stationary_solution hd hq he
  have i : Integrable (fun w => η*full d q η (stationary d q η) w) (roots d) :=
    unit_int (measurable_const.mul (measurable_full S.meas)) (S.monomer he)
  obtain ⟨j,J⟩ := integral_incident (measurable_occ S.meas) S.occ_int
  have H := integral_congr_ae (f := fun w => diag d q η (stationary d q η) w +
    η*full d q η (stationary d q η) w + incident (occ d (stationary d q η)) w)
    (g := fun _ => (1:ℝ)) S.budget
  have ij : Integrable (fun w => diag d q η (stationary d q η) w +
      η*full d q η (stationary d q η) w) (roots d) := S.int_diag.add i
  rw [integral_add ij j, integral_add S.int_diag i, J, integral_diag hd hq he] at H
  simpa [monoMean] using H

lemma monoMean_small (hd : 1 < (d:ℝ)) (hq : 0 < q) (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), 0 ≤ monoMean d q η ∧ monoMean d q η < ε := by
  have dp := zero_lt_one.trans hd
  filter_upwards [self_mem_nhdsWithin,tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0),
    tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (-(|log q|+(d+3+log d))/(2*ε)))]
    with η (he : 0 < η) hn hb
  have S := stationary_solution dp hq he
  have H := compare hd hq he (diagonal_flow d)
  simp only [integral_const,probReal_univ,one_smul] at H
  have p : 0 ≤ regularized d q η := by
    rw [← integral_diag dp hq he]; exact integral_nonneg_of_ae (S.diag_mem.mono fun _ h => h.1.le)
  have m : 0 ≤ monoMean d q η := integral_nonneg_of_ae ((S.monomer he).mono fun _ h => h.1)
  have f : regularized d q η ≤ 1 := by
    linarith [radial_balance dp hq he,mul_nonneg dp.le
      (integral_nonneg_of_ae (S.occ_mem.mono fun _ h => h.1))]
  have F : -(1-regularized d q η)*log q ≤ |log q| := by
    nlinarith [neg_le_abs (log q),abs_nonneg (log q),mul_nonneg p (abs_nonneg (log q))]
  refine ⟨m,?_⟩
  by_contra! k
  unfold monoMean at k
  linarith [(lt_div_iff₀ (by positivity : 0 < 2*ε)).mp hb,mul_le_mul_of_nonpos_right k hn.le]

lemma message_small (hd : 1 < (d:ℝ)) (hq : 0 < q) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ),
      (poisson d).real {u | δ ≤ η * stationary d q η u} < ε := by
  filter_upwards [self_mem_nhdsWithin,monoMean_small hd hq (mul_pos hδ hε)] with η (he : 0 < η) h
  have S := stationary_solution (zero_lt_one.trans hd) hq he
  have M : Measurable (fun w => η*stationary d q η w) := measurable_const.mul S.meas
  have L : ∀ᵐ w ∂poisson d, η*stationary d q η w ∈ Icc (0:ℝ) 1 := by
    rw [← (pack_preserving d).map_eq,ae_map_iff measurable_pack.aemeasurable (M measurableSet_Icc)]
    filter_upwards [S.eqn,S.monomer he] with w a b
    rwa [a]
  have E : (∫ w, η*stationary d q η w ∂poisson d) = monoMean d q η := by
    rw [← (pack_preserving d).map_eq,integral_map measurable_pack.aemeasurable M.aestronglyMeasurable]
    exact integral_congr_ae (S.eqn.mono fun _ e => congrArg (η*·) e)
  exact lt_of_mul_lt_mul_left ((mul_meas_ge_le_integral_of_nonneg (L.mono fun _ l => l.1)
    (unit_int M L) δ).trans_lt (E.trans_lt h.2)) hδ.le


private lemma occ_le_small (hd : 0 < (d:ℝ)) (hδ : 0 < δ) (hK : 0 < K)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a ≤ η*K) (k : η*c ≤ d*δ/K) :
    a*c/(d+a*c) ≤ δ := by
  rw [div_le_iff₀ (add_pos_of_pos_of_nonneg hd (mul_nonneg ha hc))]
  linarith [mul_le_mul_of_nonneg_right h hc,(le_div_iff₀ hK).mp k,
    mul_nonneg hδ.le (mul_nonneg ha hc)]

lemma occ_estimate (A : Solution d q η x) (C : Solution d r η y) (T : Solution d t η z)
    (hδ : 0 < δ) (hK : 0 < K) {s : Set Env} (ms : MeasurableSet s)
    (H : ∀ᵐ w ∂poisson d, w ∉ s → η*x w ≤ δ/4 ∧ η*y w ≤ d*δ/K ∧
      (z w ∈ Icc b B ∨ y w ≤ η*K)) :
    (∫ e, occ d y e ∂edges d) ≤ (∫ e, occ d x e ∂edges d) + δ +
      (2*(poisson d).real s + (edges d).real (gapSet d η δ b B x y z)) := by
  let G := gapSet d η δ b B x y z
  let R := ((s ×ˢ univ) ∪ (univ ×ˢ s)) ∪ G
  have M : MeasurableSet R := ((ms.prod MeasurableSet.univ).union
    (MeasurableSet.univ.prod ms)).union (gapSet_meas A.meas C.meas T.meas)
  have U : (edges d).real R ≤ 2*(poisson d).real s + (edges d).real G := by
    refine (measureReal_union_le _ _).trans (add_le_add_left ((measureReal_union_le _ _).trans ?_) _)
    rw [measureReal_prod_prod,measureReal_prod_prod,probReal_univ]; ring_nf; exact le_rfl
  have i : Integrable (fun e => occ d x e + δ) (edges d) := A.occ_int.add (integrable_const _)
  have j : Integrable (R.indicator (1 : Edge → ℝ)) (edges d) := (integrable_const _).indicator M
  have L : (∫ e, occ d y e ∂edges d) ≤ ∫ e, occ d x e + δ + R.indicator 1 e ∂edges d := by
    refine integral_mono_ae C.occ_int (i.add j) ?_
    filter_upwards [A.occ_mem,C.occ_mem,Measure.quasiMeasurePreserving_fst.ae (H.and C.nn),
      Measure.quasiMeasurePreserving_snd.ae (H.and C.nn)] with e ⟨a,_⟩ ⟨_,c⟩ ⟨h,p⟩ ⟨k,l⟩
    by_cases E : e ∈ R
    · rw [indicator_of_mem E,Pi.one_apply]; linarith
    rw [indicator_of_notMem E,add_zero]
    obtain ⟨i,j,u⟩ := h (fun z => E (.inl (.inl ⟨z,mem_univ _⟩)))
    obtain ⟨m,n,v⟩ := k (fun z => E (.inl (.inr ⟨mem_univ _,z⟩)))
    rcases u with u | u
    · rcases v with v | v
      · exact le_of_not_ge (fun g => E (.inr ⟨g,i,m,u,v⟩))
      have g := occ_le_small A.hd hδ hK l p v j
      rw [← occ_swap e]
      exact g.trans (le_add_of_nonneg_left a)
    exact (occ_le_small A.hd hδ hK p l u n).trans (le_add_of_nonneg_left a)
  rw [integral_add i j, integral_indicator_one M,integral_add A.occ_int (integrable_const _),
    integral_const,probReal_univ,one_smul] at L
  exact L.trans (add_le_add_right U _)

end SparseLaw.Flow
