module

public import SparseLaw.Slightly.FastField

@[expose] public section


/-! # Continuity of all cubic fixed laws

Use the moving-parameter assertion for a single test on the original
Poisson tree. At each parameter choose a small positive field so that
the test is close to its limit there. Along the resulting diagonal the
test tends to its value at the limiting parameter. This identifies every
weak limit on the compactified mark space by the tests X/(X+t).

There is no circularity: the interpolation argument for one message uses
only the earlier closedness lemma for parameters at least one half.
-/
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slightly
open Stationary Stationary.Tree

variable {x t : ℝ}

private def transform (x t : ℝ) := 2 * ∫ z, RR t z ∂fix (x-1)
private def finiteTest (x t e : ℝ) :=
  e⁻¹ * treeSti (1+e).toNNReal (e^3) t (1-e*x)

private lemma diagonal {e y : ℕ → ℝ} (he : ∀ k, 0 < e k) (h0 : Tendsto e atTop (𝓝 0))
    (hy : Tendsto y atTop (𝓝 x)) (hp : ∀ k, e k*y k < 1) (hx : 0 < x) (ht : 0 < t) :
    Tendsto (fun k => finiteTest (y k) t (e k)) atTop (𝓝 (transform x t)) := by
  have S : Scale (fun k => (1+e k).toNNReal) e (fun k => e k^3) :=
    ⟨he,h0,fun k => Real.coe_toNNReal _ (by linarith [he k]), fun k => pow_pos (he k) 3,
      h0.congr fun k => by have := (he k).ne'; field_simp⟩
  have T := (S.approach hy (fun k => sub_pos.mpr (hp k))).one_message hx (Rt_test ht)
  simpa only [finiteTest, transform, treeSti, sti, RR, Rt] using T

private lemma pick_width (hx : 0 < x) (ht : 0 < t) {r : ℝ} (hr : 0 < r) :
    ∃ e ∈ Ioo 0 r, e*x < 1 ∧ |finiteTest x t e - transform x t| < r := by
  let e (k : ℕ) := 1/(x+1)*(1/((k:ℝ)+1))
  have he (k : ℕ) : 0 < e k := by unfold e; positivity
  have h0 : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/(x+1))
  have hp (k : ℕ) : e k*x < 1 := by
    have : 0 ≤ (k:ℝ) := k.cast_nonneg
    unfold e
    field_simp
    nlinarith
  have T := diagonal he h0 (y := fun _ => x) tendsto_const_nhds hp hx ht
  obtain ⟨k,a,b⟩ := ((h0.eventually (gt_mem_nhds hr)).and (Metric.tendsto_nhds.mp T _ hr)).exists
  exact ⟨e k,⟨he k,a⟩,hp k,by rwa [← Real.dist_eq]⟩

private lemma transform_limit {y : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 x))
    (hx : 0 < x) (ht : 0 < t) :
    Tendsto (fun k => transform (y k) t) atTop (𝓝 (transform x t)) := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hy.eventually (lt_mem_nhds hx))
  rw [← tendsto_add_atTop_iff_nat n]
  have hy' := hy.comp (tendsto_add_atTop_nat n)
  let r (k : ℕ) := 1/((k:ℝ)+1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose e he hp ha using fun k => pick_width (hn (k+n) (Nat.le_add_left _ _)) ht
    (show 0 < r k by unfold r; positivity)
  have h0 := squeeze_zero (fun k => (he k).1.le) (fun k => (he k).2.le) hr
  have T := diagonal (fun k => (he k).1) h0 hy' hp hx ht
  have D : Tendsto (fun k => finiteTest (y (k+n)) t (e k) - transform (y (k+n)) t)
      atTop (𝓝 0) := squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact (ha k).le) hr
  simpa [Function.comp_def] using T.sub D

/-- Every fixed law varies weakly continuously, including both endpoints
of the compactified mark space in the weak convergence test. -/
theorem fixed_continuous {y : ℕ → ℝ} {ν : ℕ → Measure ℝ≥0∞}
    (F : ∀ k, Fixed (y k-1) (ν k)) (hy : Tendsto y atTop (𝓝 x)) (hx : 0 < x) :
    WeakTo ν (fix (x-1)) := by
  have prob k := (F k).prob
  have := (fix_fixed hx).prob
  intro f hf
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ρ,hρ,φ,hφ,W⟩ := weak_subseq (fun k => ν (ns k))
  have eq : ρ = fix (x-1) := by
    apply ext_RR _ (by simp)
    intro t ht
    have L := (transform_limit hy hx ht).comp (hns.comp hφ.tendsto_atTop)
    have A := (W _ (RR_cont ht)).const_mul 2
    apply mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0)
    refine tendsto_nhds_unique A (L.congr fun k => ?_)
    simp only [Function.comp_apply, transform, (F _).eq_fix]
  rw [eq] at W
  exact ⟨φ,W f hf⟩

end SparseLaw.Slightly
