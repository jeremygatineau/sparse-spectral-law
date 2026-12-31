module

public import SparseLaw.Slope.CornerSecant
public import SparseLaw.Slope.PositiveUniform

@[expose] public section


/-! # Pass from the conditional means to a bound for the whole window -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly
open SpectralEdge Slope Slope.Survival Slope.Survival.Corner

variable {μ : ℝ≥0 → Measure ℂ} [∀ d, IsProbabilityMeasure (μ d)]
  (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d))
include hμ

lemma corner_value {d : ℝ≥0} {D : ℝ} (T : Trial d D) {x : ℝ} (p : 0 < x)
    (q : (T.q:ℝ) = 1-((d:ℝ)-1)*x) :
    radialWindow μ (d,x)/x = s d/((d:ℝ)-1)*T.ratio := by
  have h := T.hd
  have i := sub_pos.mpr h
  have j := Trial.sp h
  have a := matches_radial h (hμ d h) T.q
  simp only [radialWindow,h.ne',ite_false,Real.toNNReal_coe,← q,a,T.radial,Trial.w]
  rw [q]
  field_simp
  ring

lemma window_at_edge {d : ℝ} (h : 1 ≤ d) :
    firstSlope μ (d,0) = 1/d := by
  have e := Real.coe_toNNReal d (zero_le_one.trans h)
  have p : 1 ≤ (d.toNNReal:ℝ) := by rwa [e]
  have l := (window_slope (μ := μ) p (hμ _)).derivWithin (uniqueDiffWithinAt_Ici 0)
  simpa only [e,firstSlope] using l

theorem corner_above {D : ℝ} (b : 1 < D) :
    ∃ r > (0:ℝ), ∃ C > (0:ℝ), ∀ d ∈ Ioc (1:ℝ) D, ∀ x ∈ Ioo (0:ℝ) r,
      |firstSlope μ (d,x) - 1/d| ≤ C*x := by
  obtain ⟨η,p,K,k,h⟩ := uniform_ratio D
  have g := zero_lt_one.trans b
  let r := min (1/D) (min (η/D) ((1/(8*D))/D))
  have rp : 0 < r := by unfold r; positivity
  refine ⟨r,rp,2*K,by positivity,?_⟩
  intro t ht x hx
  let d := t.toNNReal
  have e : (d:ℝ) = t := Real.coe_toNNReal _ (zero_lt_one.trans ht.1).le
  have hd : 1 < (d:ℝ) := by rw [e]; exact ht.1
  have E := sub_pos.mpr hd
  have a := Trial.sp hd
  have m (y : ℝ) (hy : y ∈ Ioo 0 r) : ((d:ℝ)-1)*y < 1 := by
    have l := (lt_div_iff₀ g).mp (hy.2.trans_le (min_le_left _ _))
    rw [e]
    linarith only [l,mul_le_mul_of_nonneg_right ht.2 hy.1.le,hy.1]
  have w (y : ℝ) (hy : y ∈ Ioo 0 r) : ((d:ℝ)-1)*y / s d ≤ D*y := by
    rw [div_le_iff₀ a]
    have j := (Trial.roots hd).1.trans (mul_le_mul_of_nonneg_right
      (e.le.trans ht.2) a.le)
    linarith only [mul_le_mul_of_nonneg_right j hy.1.le]
  have V (y : ℝ) (hy : y ∈ Ioo 0 r) :
      ∃ A : Trial d D, (A.q:ℝ) = 1-((d:ℝ)-1)*y ∧ A.w ≤ η := by
    have l := hy.2.trans_le (min_le_right _ _)
    have i := (lt_div_iff₀ g).mp (l.trans_le (min_le_right _ _))
    have j := (lt_div_iff₀ g).mp (l.trans_le (min_le_left _ _))
    refine ⟨⟨hd,e.le.trans ht.2,⟨1-((d:ℝ)-1)*y,sub_pos.mpr (m y hy),
      sub_lt_self _ (mul_pos E hy.1)⟩,?_⟩,rfl,?_⟩
    all_goals
      change (1-(1-((d:ℝ)-1)*y))/s d ≤ _
      rw [sub_sub_cancel]
      exact (w y hy).trans (by linarith only [i,j])
  rw [← e]
  let F := fun y => radialWindow μ ((d:ℝ),y)
  have j : F 0 = 0 := by
    have u := (Stationary.model_taylor (MatrixEdge.model hd (hμ d hd)) hd).1 1 le_rfl
    simp [F,radialWindow,hd.ne',show MatrixEdge.radial d (μ d) 1 = 1 from u]
  have A := window_slope (μ := μ) hd.le (hμ d)
  have W : ((d:ℝ),x) ∈ openWindow := ⟨hd,hx.1,m x hx⟩
  apply secant hx.1 hx.2 j A (first_deriv hμ W)
  intro u hu v hv
  obtain ⟨X,q,l⟩ := V u hu
  obtain ⟨Y,t,n⟩ := V v hv
  unfold F
  rw [corner_value hμ Y hv.1 t,corner_value hμ X hu.1 q,← mul_sub,abs_mul,
    abs_of_pos (div_pos a E)]
  apply (mul_le_mul_of_nonneg_left (h X Y l n) (div_pos a E).le).trans
  rw [Trial.w,Trial.w,t,q,sub_sub_cancel,sub_sub_cancel,← sub_div,← mul_sub,abs_div,
    abs_mul,abs_of_pos E,abs_of_pos a]
  exact le_of_eq (by field_simp)

end SparseLaw.Slightly
