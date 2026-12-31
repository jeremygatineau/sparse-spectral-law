module

public import SparseLaw.Tree.Moments
public import SparseLaw.Tree.Realization
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! # Uniform moments from tightness above the reciprocal branching threshold

At a sufficiently high even order the diagonal part of the Poisson moment
contracts. Hölder on the tail makes the lower-order remainder absorbable. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal
noncomputable section
namespace SparseLaw.MessageLaw
open Stationary Stationary.Tree AmplitudeEdge

variable {d : ℝ≥0} {l u q η : ℝ}

private lemma norm_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} (hp : 0 < p) (a : ℝ) :
    lpNorm (fun _ : Ω => a) p μ = |a| := by
  rw [lpNorm_const' (by exact_mod_cast hp.ne') (by simp)]
  simp

/-- A tail bound at one cutoff controls the lower norm with prescribed slope. -/
lemma norm_of_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {x : Ω → ℝ} {n : ℕ} (hn : 0 < n)
    (mx : Measurable x) (nn : ∀ᵐ w ∂μ, 0 ≤ x w)
    (hx : MemLp x (2*n+2 : ℕ) μ) {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (ht : μ.real {w | B < x w} ≤ δ^(n*(2*n+2))) :
    lpNorm x (2*n : ℕ) μ ≤ B + δ * lpNorm x (2*n+2 : ℕ) μ := by
  let s := {w | B < x w}
  have ms : MeasurableSet s := measurableSet_lt measurable_const mx
  let g := s.indicator (1 : Ω → ℝ)
  have mg : Measurable g := measurable_one.indicator ms
  let r := n*(2*n+2)
  have hr : 0 < r := by unfold r; positivity
  have hg : MemLp g r μ := MemLp.indicator ms.nullMeasurableSet (memLp_const (1 : ℝ))
  have small : lpNorm g r μ ≤ δ := by
    apply le_of_pow_le_pow_left₀ hr.ne' hδ.le
    rw [lpNorm_pow hr.ne' mg.aestronglyMeasurable]
    have e (w) : |g w|^r = s.indicator (1 : Ω → ℝ) w := by
      by_cases h : w ∈ s <;> simp [g, h, hr.ne']
    simp_rw [e]
    rw [integral_indicator_one ms]
    exact ht
  have : ENNReal.HolderTriple r (2*n+2 : ℕ) (2*n : ℕ) := by
    apply ENNReal.HolderTriple.of_toReal
    rw [Real.holderTriple_iff]
    simp only [ENNReal.toReal_natCast, r]
    push_cast
    refine ⟨?_, by positivity, by positivity⟩
    field_simp
    ring
  have prod := eLpNorm_smul_le_mul_eLpNorm (p := r) (q := (2*n+2 : ℕ)) (r := (2*n : ℕ))
    hg.aestronglyMeasurable hx.aestronglyMeasurable
  have t := ENNReal.toReal_mono (ENNReal.mul_ne_top hg.eLpNorm_ne_top hx.eLpNorm_ne_top) prod
  rw [ENNReal.toReal_mul] at t
  have bound : lpNorm (fun w => g w * x w) (2*n : ℕ) μ ≤ δ * lpNorm x (2*n+2 : ℕ) μ :=
    t.trans (mul_le_mul_of_nonneg_right small lpNorm_nonneg)
  have m : MemLp (fun w => g w * x w) (2*n : ℕ) μ := MemLp.mul hg hx
  have c : MemLp (fun _ : Ω => B) (2*n : ℕ) μ := memLp_const _
  have dom : ∀ᵐ w ∂μ, ‖x w‖ ≤ ‖B + g w * x w‖ := by
    filter_upwards [nn] with w hw
    by_cases h : w ∈ s
    · simp [g, h, abs_of_nonneg hw, abs_of_nonneg (add_nonneg hB.le hw), hB.le]
    · have e : x w ≤ B := le_of_not_gt h
      simp [g, h, abs_of_nonneg hw, abs_of_nonneg hB.le, e]
  refine le_trans (ENNReal.toReal_mono (c.add m).eLpNorm_ne_top
    (eLpNorm_mono_ae mx.aestronglyMeasurable dom)) ?_
  refine (lpNorm_add_le c (g := fun w => g w * x w) (by exact_mod_cast
    (by omega : 1 ≤ 2*n))).trans ?_
  rw [norm_const (by omega), abs_of_pos hB]
  exact add_le_add le_rfl bound

/-- Removing the centering assumption costs only a lower-order term. -/
lemma side_bound (hd : 0 < (d:ℝ)) {j : ℕ} (hj : 0 < j) (even : Even j)
    {c : ℝ} (hc : 0 < c) (gain : (d:ℝ) ≤ (c*d)^(j+2)) :
    ∃ A : ℝ, 0 < A ∧ ∀ (b : Bool) {x : Env → ℝ}, Measurable x →
      MemLp x (j+2 : ℕ) (poisson d) →
      lpNorm (side d b x) (j+2 : ℕ) (poisson d) ≤
        c * lpNorm x (j+2 : ℕ) (poisson d) + A * lpNorm x j (poisson d) := by
  obtain ⟨C,hC,sharp⟩ := side_sharp hd even hc.le gain
  obtain ⟨D,hD,coarse⟩ := side_lp hd (j+2)
  refine ⟨c + 2*C + D, by positivity, ?_⟩
  intro b x mx hx
  let m := ∫ w, x w ∂poisson d
  let z := fun _ : Env => m
  have hz : MemLp z (j+2 : ℕ) (poisson d) := memLp_const _
  have hjx : MemLp x j (poisson d) := hx.mono_exponent (by exact_mod_cast Nat.le_add_right j 2)
  have hm : |m| ≤ lpNorm x j (poisson d) := by
    simpa [m] using abs_moment_le hjx (j := 1) hj
  have hzero : (∫ w, (x-z) w ∂poisson d) = 0 := by
    change (∫ w, x w - m ∂poisson d) = 0
    rw [integral_sub (hx.integrable (by exact_mod_cast (by omega : 1 ≤ j+2)))
      (integrable_const m)]
    simp [m]
  have s := sharp b (mx.sub (measurable_const (a := m))) (hx.sub hz) hzero
  have t := (coarse b measurable_const hz).2
  have sub {p : ℕ} (hp : 0 < p) (h : MemLp x p (poisson d)) :
      lpNorm (x-z) p (poisson d) ≤ lpNorm x p (poisson d) + lpNorm x j (poisson d) := by
    refine (lpNorm_sub_le h (by exact_mod_cast hp)).trans ?_
    unfold z
    rw [norm_const hp]
    exact add_le_add le_rfl hm
  have e : side d b x = side d b (x-z) + side d b z := by
    funext w
    exact (sub_add_cancel (side d b x w) (side d b z w)).symm.trans
      (congrArg (· + side d b z w) (side_sub x z w).symm)
  rw [e]
  refine (lpNorm_add_le (memLp_side hd (mx.sub measurable_const) (hx.sub hz))
    (by exact_mod_cast (by omega : 1 ≤ j+2))).trans ((add_le_add s t).trans ?_)
  rw [norm_const (by omega)]
  linarith only [mul_le_mul_of_nonneg_left (sub (by omega) hx) hc.le,
    mul_le_mul_of_nonneg_left (sub hj hjx) hC, mul_le_mul_of_nonneg_left hm hD]

/-- Positive width gives integrability at each parameter and the recursion
bounds the output by the shifted child sum. -/
lemma stationary_norm (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η)
    {p : ℕ} (hp : 0 < p) :
    let x := stationary d q η
    MemLp x p (poisson d) ∧ q * lpNorm x p (poisson d) ≤
      η + lpNorm (side d true x) p (poisson d) := by
  let x := stationary d q η
  have L := inputs_law hd hq he
  have e := stationary_eq hd hq he
  have mx : Measurable x := (stationary_spec hd hq he).1
  have hx : MemLp x p (poisson d) := by
    apply MemLp.of_bound mx.aestronglyMeasurable (1/η)
    filter_upwards [e,L.nonneg,L.bounded hq he] with w ew a b
    simpa only [x, ew, Real.norm_eq_abs, abs_of_nonneg a] using b
  refine ⟨hx, ?_⟩
  have m : MemLp (fun _ : Env => η) p (poisson d) := memLp_const _
  have v := m.add (memLp_side (b := true) hd mx hx)
  have dom : ∀ᵐ w ∂poisson d, |(q • x) w| ≤ |η + side d true x w| := by
    filter_upwards [e,L.nonneg,L.positive he] with w ew a ⟨hu,hv⟩
    change |q * stationary d q η w| ≤ _
    rw [ew, abs_of_nonneg (mul_nonneg hq.le a)]
    have D : 0 < q + (inputs d q η).U w * (inputs d q η).V w := by positivity
    have eq := (eq_div_iff D.ne').mp ew
    rw [ew] at eq
    refine le_trans (b := (inputs d q η).V w) ?_ ?_
    · linarith only [eq, mul_nonneg a (mul_nonneg hu.le hv.le)]
    · simp only [inputs, branchInput_side, x]
      exact le_abs_self _
  have t := (lpNorm_mono_ae' v (measurable_const.mul mx) dom).2
  change lpNorm (q • x) _ _ ≤ _ at t
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_of_pos hq] at t
  refine t.trans ((lpNorm_add_le m (by exact_mod_cast hp)).trans ?_)
  rw [norm_const hp, abs_of_pos he]

/-- On a compact interval above 1/d, uniform tightness as the width
decreases to zero implies bounded moments of every fixed order. -/
theorem moments (hd : 1 < (d:ℝ)) (hl : 1/(d:ℝ) < l) (hu : 0 < u)
    (tight : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧
      ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ q ∈ Set.Icc l u,
        (poisson d).real {w | B < stationary d q η w} ≤ ε) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ q ∈ Set.Icc l u,
      (∫ w, (stationary d q η w)^k ∂poisson d) ≤ C := by
  have dp : 0 < (d:ℝ) := by linarith
  obtain ⟨c,hc,cl⟩ := exists_between hl
  have cp : 0 < c := lt_trans (by positivity) hc
  have cd := (div_lt_iff₀ dp).mp hc
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (d:ℝ) cd
  let n := m+k+1
  have hn : 0 < n := by unfold n; omega
  have gain : (d:ℝ) ≤ (c*d)^(2*n+2) :=
    hm.le.trans (pow_le_pow_right₀ cd.le (by unfold n; omega))
  obtain ⟨A,hA,hside⟩ := side_bound dp (by omega : 0 < 2*n) (even_two_mul n) cp gain
  let δ := (l-c)/(2*A)
  have hδ : 0 < δ := div_pos (sub_pos.mpr cl) (by positivity)
  have gap : 0 < l-c-A*δ := by
    have eq : A*δ = (l-c)/2 := by unfold δ; field_simp
    linarith
  obtain ⟨B,hB,tail⟩ := tight (δ^(n*(2*n+2))) (by positivity)
  let R := (u+A*B)/(l-c-A*δ)
  have hR : 0 < R := div_pos (by positivity) gap
  refine ⟨R^k, pow_pos hR _, ?_⟩
  filter_upwards [tail, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hu)] with η ht he heu
  intro q hq
  have qp : 0 < q := lt_of_lt_of_le (cp.trans cl) hq.1
  have ep : 0 < η := he
  have eu : η < u := heu
  obtain ⟨mx,F,_⟩ := stationary_spec dp qp ep
  have nn := ae_of_ae_map mx.aemeasurable F.nonneg
  obtain ⟨hx,rec⟩ := stationary_norm dp qp ep (by omega : 0 < 2*n+2)
  have low := norm_of_tail hn mx nn hx hB hδ (ht q hq)
  have high := rec.trans (add_le_add le_rfl (hside true mx hx))
  refine (le_abs_self _).trans ((abs_moment_le hx (by unfold n; omega : k ≤ 2*n+2)).trans
    (pow_le_pow_left₀ lpNorm_nonneg ?_ k))
  unfold R
  rw [le_div_iff₀ gap]
  have lower := mul_le_mul_of_nonneg_right hq.1
    (lpNorm_nonneg (f := stationary d q η) (p := (2*n+2 : ℕ)) (μ := poisson d))
  linarith only [lower, high, eu, mul_le_mul_of_nonneg_left low hA.le]

end SparseLaw.MessageLaw
