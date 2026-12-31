module

public import SparseLaw.Slope.StarsLawMass
public import SparseLaw.Slope.StarsEvent
public import SparseLaw.Slope.StarsScalar
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Lower slopes from the mean cost of two stars -/

open MeasureTheory Filter Topology Set Real
open scoped NNReal
noncomputable section
namespace SparseLaw.Slope.Stars
open Flow Stationary Stationary.Tree

private lemma two_means {d : ℝ≥0} {D : Star → ℝ} (i : Integrable D (roots d))
    {s : Set Star} (ms : MeasurableSet s) {β C v a : ℝ}
    (mass : β ≤ (roots d).real s) (hc : 0 < C)
    (nn : ∀ᵐ w ∂roots d, 0 ≤ D w)
    (bound : ∀ᵐ w ∂roots d, w ∈ s → a^2 ≤ C*(v^2 + (D (skipIn w) + D w))) :
    a^2*β ≤ C*(v^2 + 2*(∫ w, D w ∂roots d)) := by
  have P := skipIn_preserving d
  have j : Integrable (fun w => D (skipIn w)) (roots d) := P.integrable_comp_of_integrable i
  have e := (integral_map (μ := roots d) (f := D) P.measurable.aemeasurable
    (show AEStronglyMeasurable D ((roots d).map skipIn) by rw [P.map_eq]; exact i.1)).symm
  rw [P.map_eq] at e
  refine (mul_le_mul_of_nonneg_left mass (sq_nonneg a)).trans ?_
  rw [← integral_indicator_one ms, ← integral_const_mul]
  calc
    _ ≤ ∫ w, C*(v^2 + (D (skipIn w) + D w)) ∂roots d := by
      refine integral_mono_ae (((integrable_const (1 : ℝ)).indicator ms).const_mul _)
        (((integrable_const _).add (j.add i)).const_mul _) ?_
      filter_upwards [nn,P.quasiMeasurePreserving.ae nn,bound] with w h k b
      by_cases hw : w ∈ s
      · rw [indicator_of_mem hw, Pi.one_apply, mul_one]
        exact b hw
      rw [indicator_of_notMem hw, mul_zero]
      exact mul_nonneg hc.le (add_nonneg (sq_nonneg _) (add_nonneg k h))
    _ = _ := by
      have k : Integrable (fun w => D (skipIn w) + D w) (roots d) := j.add i
      rw [integral_const_mul, integral_add (integrable_const _) k, integral_add j i,
        e, integral_const, probReal_univ, one_smul, two_mul]

private lemma secant {β C l q t A : ℝ} (hc : 0 < C) (hb : 0 < β)
    (hl : 0 < l) (ht : l ≤ t) (h : t < q)
    (b : (q-t)^2*β ≤ C*(2*(A*log (q/t)))) :
    β*l/(2*C)*(q-t) ≤ A := by
  have pt := hl.trans_le ht
  have p := sub_pos.mpr h
  have g := log_pos ((one_lt_div pt).mpr h)
  have ha : 0 ≤ A := by
    by_contra! neg
    exact (not_lt_of_ge ((by positivity : 0 ≤ (q-t)^2*β).trans b))
      (mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg (by norm_num)
        (mul_neg_of_neg_of_pos neg g)))
  have r : log (q/t) ≤ (q-t)/l := calc
    _ ≤ q/t-1 := log_le_sub_one_of_pos (div_pos (pt.trans h) pt)
    _ = (q-t)/t := by rw [sub_div,div_self pt.ne']
    _ ≤ _ := div_le_div_of_nonneg_left p.le hl ht
  have k := b.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left r ha) (by norm_num : (0:ℝ) ≤ 2)) hc.le)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2*C)]
  apply le_of_mul_le_mul_right _ p
  convert mul_le_mul_of_nonneg_right k hl.le using 1 <;> field_simp

/-- Pointwise radial convergence gives a uniform positive lower slope on
each compact interval strictly between zero and one. -/
theorem lower {d : ℝ≥0} {l u : ℝ} (hd : 1 < (d:ℝ)) (hl : 0 < l)
    (hlu : l ≤ u) (hu : u < 1) {F : ℝ → ℝ}
    (lim : ∀ q ∈ Set.Icc l u, Tendsto (Stationary.regularized d q)
      (𝓝[>] (0:ℝ)) (𝓝 (F q))) :
    ∃ c : ℝ, 0<c ∧ ∀ {q t : ℝ}, q ∈ Set.Icc l u → t ∈ Set.Icc l u →
      t < q → c*(q-t) ≤ F q - F t := by
  have pd := zero_lt_one.trans hd
  have pl := hl
  obtain ⟨h,R,β,hh,hr,hb,m⟩ := event_mass hd hl (pl.trans_le hlu) hu
  obtain ⟨C,hc,B⟩ := price_bound hd pl hlu hu hh hr
  refine ⟨β*l/(2*C), by positivity, ?_⟩
  intro q t hq ht lt
  have pq := pl.trans_le hq.1
  have pt := pl.trans_le ht.1
  apply secant hc hb pl ht.1 lt
  have L := tendsto_const_nhds (x := C) |>.mul
    (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id : Tendsto (fun v : ℝ => v)
      (𝓝[>] 0) (𝓝 0)).pow 2).add (tendsto_const_nhds (x := (2:ℝ)) |>.mul
        (((lim q hq).sub (lim t ht)).mul_const (log (q/t)))))
  rw [zero_pow (by decide : 2 ≠ 0), zero_add] at L
  refine ge_of_tendsto L ?_
  filter_upwards [m, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with v M hv hv'
  obtain ⟨ms,mass⟩ := M q hq t ht
  have S := stationary_solution pd pq hv
  have T := stationary_solution pd pt hv
  have i := (comparison_mean S T (log_int pd pq hv) (log_int pd pt hv)).1
  change _ ≤ C*(v^2 + 2*((regularized d q v - regularized d t v)*log (q/t)))
  rw [← comparison_mean_eq pd pq pt hv]
  refine two_means i ms mass hc ((comparison_lower S T hv).mono fun _ a => a.1) ?_
  filter_upwards [event_compare pd pq pt hv h R] with w E hw
  obtain ⟨x,y,z,X,Y,Z,hx,hy,hz,hX,hY,hZ,a,b,c,e,k⟩ := E hw
  exact (B hq ht ⟨hv,le_of_lt hv'⟩ hx hy hz hX hY hZ a b c e).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right k _) hc.le)

end SparseLaw.Slope.Stars
