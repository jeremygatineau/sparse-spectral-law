module

public import SparseLaw.Slope.StarSecant
public import SparseLaw.Slope.WindowValue

@[expose] public section


/-! # Uniform strict increase through the critical face

The constants are chosen on a closed rectangle of positive inward
distances before either price and before the degree. Pass to degree
one by continuity of the value only.
-/
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slightly
open SpectralEdge MatrixEdge Slope.Survival Slope.Survival.StarBound
variable {μ : ℝ≥0 → Measure ℂ} [∀ d, IsProbabilityMeasure (μ d)]
  (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d))
include hμ

theorem window_secants {D l u : ℝ} (hD : 1 < D) (hl : 0 < l) (_j : l ≤ u) (h : (D-1)*u < 1) :
    ∃ c > (0:ℝ), ∀ d ∈ Icc (1:ℝ) D, ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, x ≤ y →
      c*(y-x) ≤ radialWindow μ (d,y)-radialWindow μ (d,x) := by
  let m := 1-(D-1)*u
  have mp : 0 < m := sub_pos.mpr h
  have L {d x : ℝ} (a : d ∈ Icc (1:ℝ) D) (b : x ∈ Icc l u) :
      (d-1)*x ≤ (D-1)*u :=
    mul_le_mul (sub_le_sub_right a.2 _) b.2 (hl.trans_le b.1).le (sub_pos.mpr hD).le
  have K : Icc (1:ℝ) D ×ˢ Icc l u ⊆ interiorWindow :=
    fun _ z => ⟨z.1.1,hl.trans_le z.2.1,(L z.1 z.2).trans_lt h⟩
  obtain ⟨r,p,B,_,U,_⟩ := compact_powers (isCompact_Icc.prod isCompact_Icc) K
  obtain ⟨a,k,b,hb,M⟩ := tail_box (B := B) p.1 (by unfold keep; positivity : 0 < keep D/12)
  let c := coeff D m a b (u-l)
  have W {d : ℝ} (e : d ∈ Ioc (1:ℝ) D) {x y : ℝ} (s : x ∈ Icc l u) (t : y ∈ Icc l u)
      (w : x < y) : c*(y-x) ≤ radialWindow μ (d,y)-radialWindow μ (d,x) := by
    have v := sub_pos.mpr e.1
    have H : d ∈ Icc (1:ℝ) D := Ioc_subset_Icc_self e
    have E := Real.coe_toNNReal d (zero_lt_one.trans e.1).le
    have dp : 1 < (d.toNNReal:ℝ) := by rw [E]; exact e.1
    let q : Fin 2 → Price := ![⟨1-(d-1)*x,sub_pos.mpr ((L H s).trans_lt h),
      sub_lt_self _ (mul_pos v (hl.trans_le s.1))⟩,⟨1-(d-1)*y,sub_pos.mpr ((L H t).trans_lt h),
      sub_lt_self _ (mul_pos v (hl.trans_le t.1))⟩]
    have N : (q 1:ℝ) ≤ q 0 := sub_le_sub_left (mul_le_mul_of_nonneg_left w.le v.le) _
    have P : m ≤ q 1 := sub_le_sub_left (L H t) _
    have J : (q 0:ℝ)-(q 1:ℝ) = ((d.toNNReal:ℝ)-1)*(y-x) := by
      rw [E]
      change (1-(d-1)*x)-(1-(d-1)*y) = _
      ring
    let f := radial d.toNNReal (μ d.toNNReal)
    have T (i) : Tendsto (Stationary.regularized d.toNNReal (q i)) (𝓝[>] (0:ℝ)) (𝓝 (f (q i))) :=
      Flow.regularized_limit dp (hμ _ dp) (q i).2.1 (Flow.radial_continuous dp (hμ _ dp) (q i).2.1)
    have R := M _ (live_spec dp (q 0)).active (U _ dp (q 0) (by
      rw [E,show (1-(q 0:ℝ))/(d-1) = x by
        change (1-(1-(d-1)*x))/(d-1) = _
        rw [sub_sub_cancel,mul_div_cancel_left₀ _ v.ne']]; exact ⟨H,s⟩))
    have A := StarBound.bound dp (by rw [E]; exact e.2 : (d.toNNReal:ℝ) ≤ D) mp k hb q P J w
      (sub_le_sub t.2 s.1) R T ((MatrixEdge.model dp (hμ _ dp)).mono N)
    rw [E] at A
    simp only [radialWindow,e.1.ne',ite_false,← sub_div,sub_sub_sub_cancel_left]
    rw [le_div_iff₀ (pow_pos v 2),mul_right_comm]
    exact A
  refine ⟨c,coeff_pos hD mp k hb _,fun d e x s y t w => ?_⟩
  rcases w.eq_or_lt with rfl|w
  · simp
  rcases e.1.eq_or_lt with rfl|j
  · have A {z : ℝ} (p : z ∈ Icc l u) :
        Tendsto (fun d => radialWindow μ (d,z)) (𝓝[>] 1) (𝓝 (radialWindow μ (1,z))) := by
      refine (window_at_one hμ (hl.trans_le p.1).le).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨(show Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1) from nhdsWithin_le_nhds).prodMk_nhds
          tendsto_const_nhds,?_⟩)
      filter_upwards [Ioc_mem_nhdsGT hD] with d hd
      exact ⟨hd.1.le,(hl.trans_le p.1).le,(L (Ioc_subset_Icc_self hd) p).trans_lt h⟩
    refine ge_of_tendsto ((A t).sub (A s)) ?_
    filter_upwards [Ioc_mem_nhdsGT hD] with d hd using W hd s t w
  exact W ⟨j,e.2⟩ s t w

/-- Rectangles of zero degree width are covered by enlargement. -/
theorem closed_secants {D l u : ℝ} (hD : 1 ≤ D) (hl : 0 < l) (j : l ≤ u) (h : (D-1)*u < 1) :
    ∃ c > (0:ℝ), ∀ d ∈ Icc (1:ℝ) D, ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, x ≤ y →
      c*(y-x) ≤ radialWindow μ (d,y)-radialWindow μ (d,x) := by
  rcases hD.eq_or_lt with e|e
  · subst D
    let Q := 1+(1/u)/2
    have p := hl.trans_le j
    have q : 1 < Q := lt_add_of_pos_right _ (by positivity)
    have i : (Q-1)*u < 1 := by
      unfold Q
      rw [add_sub_cancel_left,div_mul_eq_mul_div,div_mul_cancel₀ _ p.ne']
      norm_num
    obtain ⟨c,r,A⟩ := window_secants hμ q hl j i
    exact ⟨c,r,fun d hd => A d ⟨hd.1,hd.2.trans q.le⟩⟩
  exact window_secants hμ e hl j h

theorem positive_secants : Slope.PositiveSecants (radialWindow μ) := by
  intro z hz h
  have T : Tendsto (fun y => (z.1-1)*y) (𝓝[>] z.2) (𝓝 ((z.1-1)*z.2)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  obtain ⟨u,a,b⟩ := ((show ∀ᶠ y in 𝓝[>] z.2, z.2 < y from self_mem_nhdsWithin).and
    (T.eventually (gt_mem_nhds hz.2.2))).exists
  obtain ⟨c,p,L⟩ := closed_secants hμ hz.1 h a.le b
  refine ⟨c,p,?_⟩
  filter_upwards [Ioc_mem_nhdsGT a] with y j using
    L _ ⟨hz.1,le_rfl⟩ _ ⟨le_rfl,a.le⟩ _ ⟨j.1.le,j.2⟩ j.1.le

theorem first_positive {t : ℝ × ℝ → ℕ → ℝ}
    (E : RadialTaylor.Expansions (radialWindow μ) t) {z : ℝ × ℝ}
    (hz : z ∈ RadialTaylor.window) (h : 0 < z.2) : 0 < t z 1 :=
  Slope.positive_from_secants E (positive_secants hμ) hz h

end SparseLaw.Slightly
