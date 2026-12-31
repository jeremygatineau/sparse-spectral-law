module

public import SparseLaw.Slope.MovingDerivative
public import SparseLaw.Slope.WindowValue

@[expose] public section


/-! # Joint continuity of the interior radial density

The result includes the price 1/d. In window coordinates it covers
the open region d > 1, x > 0, (d-1)x < 1.
-/
open MeasureTheory Filter Topology Set
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly
open SpectralEdge Slope.Survival
variable {μ : ℝ≥0 → Measure ℂ} [∀ d, IsProbabilityMeasure (μ d)]
  (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d))
include hμ

theorem joint_derivative {d q : ℝ} (hd : 1 < d) (hq : q ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (fun z : ℝ × ℝ =>
      deriv (MatrixEdge.radial z.1.toNNReal (μ z.1.toNNReal)) z.2) (d,q) := by
  have dp : 1 < (d.toNNReal:ℝ) := by rwa [Real.coe_toNNReal _ (zero_lt_one.trans hd).le]
  refine tendsto_iff_seq_tendsto.mpr fun z Z => ?_
  obtain ⟨N,H⟩ := eventually_atTop.1 ((Z.fst_nhds.eventually (lt_mem_nhds hd)).and
    (Z.snd_nhds.eventually (isOpen_Ioo.mem_nhds hq)))
  let D := fun n => (z (n+N)).1.toNNReal
  have L : Tendsto (fun n => (D n:ℝ)) atTop (𝓝 (d.toNNReal:ℝ)) :=
    (show Continuous (fun t : ℝ => (t.toNNReal:ℝ)) by fun_prop).continuousAt.tendsto.comp
      (Z.fst_nhds.comp (tendsto_add_atTop_nat N))
  have p (n) : 1 < (D n:ℝ) := by
    have h : 1 < (z (n+N)).1 := (H _ (by omega)).1
    unfold D
    rwa [Real.coe_toNNReal _ (zero_lt_one.trans h).le]
  let y : ℕ → Price := fun n => ⟨(z (n+N)).2,(H _ (by omega)).2⟩
  rw [← tendsto_add_atTop_iff_nat N]
  exact moving_derivative dp p L ⟨q,hq⟩ (y := y) (Z.snd_nhds.comp (tendsto_add_atTop_nat N))
    (matches_radial dp (hμ _ dp)) (fun n => matches_radial (p n) (hμ _ (p n)))

lemma window_derivative {d x : ℝ} (hd : 1 < d) (hx : 0 < x) (h : (d-1)*x < 1) :
    HasDerivAt (fun y => radialWindow μ (d,y))
      (deriv (MatrixEdge.radial d.toNNReal (μ d.toNNReal)) (1-(d-1)*x)/(d-1)) x := by
  have p := sub_pos.mpr hd
  have dp : 1 < (d.toNNReal:ℝ) := by rwa [Real.coe_toNNReal _ (zero_lt_one.trans hd).le]
  have u : 1-(d-1)*x ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr h,sub_lt_self _ (mul_pos p hx)⟩
  have D := ((Slope.interior_density dp (hμ _ dp)).2.1 _ u).1
  have V := (D.comp x (((hasDerivAt_id' x).const_mul (d-1)).const_sub 1)).const_sub 1
  simp only [radialWindow,hd.ne',ite_false]
  exact (V.div_const ((d-1)^2)).congr_deriv (by field_simp)

theorem joint_window_derivative {d x : ℝ} (hd : 1 < d) (hx : 0 < x) (h : (d-1)*x < 1) :
    ContinuousAt (fun z : ℝ × ℝ =>
      derivWithin (fun y => radialWindow μ (z.1,y)) (Ici 0) z.2) (d,x) := by
  let P := fun z : ℝ × ℝ => (z.1,1-(z.1-1)*z.2)
  let f := fun z : ℝ × ℝ => deriv (MatrixEdge.radial z.1.toNNReal (μ z.1.toNNReal)) z.2
  have j : ContinuousAt f (P (d,x)) :=
    joint_derivative hμ hd ⟨sub_pos.mpr h,sub_lt_self _ (mul_pos (sub_pos.mpr hd) hx)⟩
  have i : ContinuousAt (f ∘ P) (d,x) :=
    j.tendsto.comp (show ContinuousAt P (d,x) by unfold P; fun_prop).tendsto
  refine (i.div (continuousAt_fst.sub continuousAt_const) (sub_pos.mpr hd).ne').congr ?_
  have c : ContinuousAt (fun z : ℝ × ℝ => (z.1-1)*z.2) (d,x) := by fun_prop
  filter_upwards [(continuous_fst.tendsto (d,x)).eventually (lt_mem_nhds hd),
    (continuous_snd.tendsto (d,x)).eventually (lt_mem_nhds hx),
    c.eventually (gt_mem_nhds h)] with w p q r
  exact ((window_derivative hμ p q r).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici _ _ (le_of_lt q))).symm

end SparseLaw.Slightly
