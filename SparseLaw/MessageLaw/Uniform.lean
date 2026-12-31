module

public import SparseLaw.MessageLaw.Base
public import SparseLaw.MessageLaw.Reference
public import SparseLaw.MessageLaw.Rounded
public import SparseLaw.MessageLaw.Radial
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Uniform bounds for rounded stationary reference laws -/

open MeasureTheory Filter Topology
open scoped NNReal

noncomputable section
namespace SparseLaw.MessageLaw
open Stationary.Tree

variable {d : ℝ≥0} {q v : ℝ} {n : ℕ}

/-- Rounding down changes the stationary mean by at most one mesh width. -/
theorem rounded_mean (hd : 0 < (d : ℝ)) (hq : 0 < q) (hv : 0 < v)
    (R : Rounded d q v n) :
    |R.P.E id - Stationary.mean d q v| ≤ 1/(n:ℝ) := by
  have ix : Integrable (stationary d q v) (poisson d) := by
    refine Integrable.congr ?_ (stationary_eq hd hq hv).symm
    simpa using (inputs_law hd hq hv).power hq hv 1
  have ir : Integrable (fun w => R.r (stationary d q v w)) (poisson d) := by
    refine ix.mono' (R.meas.comp (stationary_spec hd hq hv).1).aestronglyMeasurable ?_
    filter_upwards [R.error] with w hw
    rw [Real.norm_of_nonneg (R.nn _)]
    exact hw.1
  rw [← stationary_mean hd hq hv, ← R.eval id]
  simp only [id_eq]
  have h := integral_mono_ae ix (ir.add (integrable_const (1/(n:ℝ))))
    (R.error.mono fun _ hw => hw.2)
  simp only [Pi.add_apply] at h
  rw [integral_add ir (integrable_const _), integral_const, probReal_univ, one_smul] at h
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
    (integral_mono_ae ir ix (R.error.mono fun _ hw => hw.1)))]
  exact sub_le_iff_le_add'.mpr h

/-- One choice of constants works throughout the interval, for every rounding
and every list with the specified parameters. -/
theorem uniform_reference {l u : ℝ} (hd : 1 < (d:ℝ)) (hl : 1/(d:ℝ) < l)
    (hu : 0 < u) (hu' : u < 1) (k : ℕ) :
    ∃ a M : ℝ, 0 < a ∧ 1 ≤ M ∧ ∃ n₀ : ℕ, ∀ᶠ v in 𝓝[>] (0:ℝ),
      ∀ n : ℕ, n₀ ≤ n → ∀ q ∈ Set.Icc l u, ∀ R : Rounded d q v n,
      ∀ L : ListParams n, L.d = (d:ℝ) → L.v = v → ∀ hq : 0 < q,
      a ≤ R.P.E id ∧ R.P.E id ≤ M ∧ R.P.E (fun x => x^2) ≤ M ∧
      R.P.E (fun x => x^k) ≤ M ∧
      (∫ w, stationary d q v w ^ 2 ∂poisson d) ≤ M ∧
      (∫ w, stationary d q v w ^ k ∂poisson d) ≤ M ∧
      Stationary.mean d q v ≤ M ∧ |R.P.E id - Stationary.mean d q v| ≤ 1/(n:ℝ) ∧
      disc (update q hq (base L R.P) (base L R.P)) R.P ≤ M/n ∧
      |radial q (base L R.P) (base L R.P) - Stationary.regularized d q v| ≤ M/n := by
  have pd := zero_lt_one.trans hd
  have pl : 0 < l := lt_trans (by positivity) hl
  obtain ⟨c,hc,low⟩ := lower_mean hd hl hu hu'
  obtain ⟨A,hA,one⟩ := uniform_moment hd hl hu 1
  obtain ⟨B,hB,two⟩ := uniform_moment hd hl hu 2
  obtain ⟨D,hD,four⟩ := uniform_moment hd hl hu 4
  obtain ⟨K,hK,mom⟩ := uniform_moment hd hl hu k
  obtain ⟨C,hC,err⟩ := stationary_reference_error hd pl (add_pos hB hD)
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (max (2*(d:ℝ)) (2/c))
  let M := 1 + A + B + K + C
  have ma : A ≤ M := by unfold M; linarith
  have mb : B ≤ M := by unfold M; linarith
  have mk : K ≤ M := by unfold M; linarith
  have mc : C ≤ M := by unfold M; linarith
  refine ⟨c/2, M, by positivity, by unfold M; linarith, n₀, ?_⟩
  filter_upwards [low, one, two, four, mom, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with v hlow h1 h2 h4 hk (hv : 0 < v) (hv' : v < 1)
  intro n hn q hq R L ld lv pq
  have ⟨nd,nc⟩ := max_le_iff.mp (hn₀.le.trans (Nat.cast_le.mpr hn))
  have pn : (0:ℝ) < n := lt_of_lt_of_le (by positivity) nd
  have mesh : 1/(n:ℝ) ≤ c/2 := by
    rw [div_le_iff₀ pn]
    linarith only [(div_le_iff₀ hc).mp nc]
  have close := rounded_mean pd pq hv R
  have first := h1 q hq
  simp only [pow_one, stationary_mean pd pq hv] at first
  have upper : R.P.E id ≤ Stationary.mean d q v := by
    rw [← stationary_mean pd pq hv]
    change R.P.E (fun x => x) ≤ _
    simpa only [pow_one] using R.moment 1
  have second := (h2 q hq).trans mb
  have kth := (hk q hq).trans mk
  obtain ⟨fix,rad⟩ := err n nd q v hq.1 hv hv'.le
    ((h2 q hq).trans (le_add_of_nonneg_right hD.le))
    ((h4 q hq).trans (le_add_of_nonneg_left hB.le))
    L ld lv R.P R.r R.meas R.finite R.nn R.error R.eval R.moment
  have scale := div_le_div_of_nonneg_right mc pn.le
  exact ⟨by linarith only [hlow q hq, (abs_le.mp close).1, mesh],
    upper.trans (first.trans ma), (R.moment 2).trans second, (R.moment k).trans kth,
    second, kth, first.trans ma, close, fix.trans scale, rad.trans scale⟩

end SparseLaw.MessageLaw
