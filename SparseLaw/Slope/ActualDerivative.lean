module

public import SparseLaw.Slope.FrozenPrice

@[expose] public section


/-! # The derivative at a fixed interior price

An exact secant uses the averaged inverse. To differentiate, freeze its
solution at the limiting price. The error divided by the price increment
is bounded by the uniform value error times a logarithmic secant.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Stationary LogInsert LogInsert.Segment
variable {d : ℝ≥0} (hd : 1 < (d:ℝ)) (x : Price)

def project (t : ℝ) : Price := if h : t ∈ Ioo (0:ℝ) 1 then ⟨t,h⟩ else x

lemma project_at : Tendsto (project x) (𝓝 (x:ℝ)) (𝓝 x) := by
  rw [tendsto_subtype_rng]
  refine tendsto_id.congr' ?_
  filter_upwards [isOpen_Ioo.mem_nhds x.2] with t h
  simp [project,h]

def Matches (F : ℝ → ℝ) := ∀ x : Price, F x = meanRead d (law hd x) x

lemma exact_change {F : ℝ → ℝ} (H : Matches hd F) (y : Price) {k : C1}
    (e : (between hd x (x,y)).system 1 k = (between hd x (x,y)).forcing) :
    F y-F x = meanRead d (law hd x) y - meanRead d (law hd x) x +
      price d (law hd x) x y (anti k.val) := by
  rw [H,H]
  exact secant (b := base hd x) y.2.1 x.2.1 (spec hd x).1.1 (spec hd y).1.1
    (live_spec hd x) (live_spec hd y) e

lemma freeze {F : ℝ → ℝ} (H : Matches hd F) (y : Price) {k g : C1}
    (e : (between hd x (x,y)).system 1 g = (between hd x (x,y)).forcing) :
    |slope F (x:ℝ) y - slope ((base hd x).curve k.val) (x:ℝ) y| ≤
      ‖g.val-k.val‖ * |slope log (x:ℝ) y| := by
  let b := base hd x
  rw [slope_def_field,slope_def_field,slope_def_field,exact_change hd x H y e,
    b.curve_eq y.2.1,show (base hd x).curve k.val x = meanRead d (law hd x) x from b.curve_base k.val,← sub_div,abs_div,abs_div,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  have j := b.shift_diff y.2.1 g.val k.val
  change |meanRead b.d b.a y - meanRead b.d b.a b.q + price b.d b.a b.q y (anti g.val) -
    (meanRead b.d b.a y + price b.d b.a b.q y (anti k.val)-meanRead b.d b.a b.q)| ≤ _
  convert j using 2
  · ring
  · rfl

theorem derivative {F : ℝ → ℝ} (H : Matches hd F) :
    ∃ k : C1, (base hd x).probe.system 1 k = (base hd x).probe.forcing ∧
      HasDerivAt F (∫ z, pay k.val x z ∂(base hd x).pair) (x:ℝ) := by
  let b := base hd x
  let j := fun t => (x,project x t)
  have L : Tendsto j (𝓝[≠] (x:ℝ)) (𝓝 (x,x)) :=
    (tendsto_const_nhds.prodMk_nhds (project_at x)).mono_left nhdsWithin_le_nhds
  obtain ⟨k,K,g,G,V⟩ := b.response_limit (fun t => between hd x (j t))
    (fun δ h => L.eventually (tracks hd x h))
  refine ⟨k,K,hasDerivAt_iff_tendsto_slope.mpr ?_⟩
  have M := (b.curve_deriv k.val).tendsto_slope
  have T : Tendsto (fun t => ‖(g t).val-k.val‖ * |slope log (x:ℝ) t|) (𝓝[≠] (x:ℝ)) (𝓝 0) := by
    simpa using (V.sub (tendsto_const_nhds (x := k.val))).norm.mul
      (Real.hasDerivAt_log x.2.1.ne').tendsto_slope.abs
  have E : Tendsto (fun t => slope F (x:ℝ) t - slope (b.curve k.val) (x:ℝ) t)
      (𝓝[≠] (x:ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ T
    filter_upwards [G,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds x.2)] with t h ht
    have l := freeze hd x H (project x t) (k := k) h
    simpa only [project,dite_eq_left ht,b,Real.norm_eq_abs] using l
  have m : Tendsto (slope (b.curve k.val) (x:ℝ)) (𝓝[≠] (x:ℝ))
      (𝓝 (∫ z, pay k.val x z ∂b.pair)) := M
  simpa only [zero_add,sub_add_cancel] using E.add m

end SparseLaw.Slope.Survival
