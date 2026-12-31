module

public import SparseLaw.Slope.MovingLaws
public import SparseLaw.Slope.InteriorDensity

@[expose] public section


/-! # Joint continuity of the spectral radial observable above degree one -/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival
open SpectralEdge Stationary LogInsert.Segment

variable {d : ℝ≥0} {D : ℕ → ℝ≥0} (hd : 1 < (d:ℝ)) (hD : ∀ n, 1 < (D n:ℝ))
    (L : Tendsto (fun n => (D n:ℝ)) atTop (𝓝 d))

include L in
theorem moving_read (x : Price) {y : ℕ → Price}
    (P : Tendsto (fun n => (y n:ℝ)) atTop (𝓝 (x:ℝ))) :
    Tendsto (fun n => meanRead (D n) (law (hD n) (y n)) (y n)) atTop
      (𝓝 (meanRead d (law hd x) x)) := by
  have I := input_limit (a := law hd x) (m := fun n => law (hD n) (y n)) (η := 0)
    (v := fun _ => 0) (zero_lt_one.trans hd) L tendsto_const_nhds (moving_law hd hD L x P)
  let l := (x:ℝ)/2
  have hl := half_pos x.2.1
  let f := fun z : Triple => LogInsert.Segment.read (max l z.1) z.2
  have c : Continuous f := by
    unfold f LogInsert.Segment.read
    fun_prop (disch := intro z; exact (add_pos_of_pos_of_nonneg (hl.trans_le (le_max_left ..))
      (le_max_left ..)).ne')
  have b (z : Triple) : ‖f z‖ ≤ 1 := read_bound (hl.trans_le (le_max_left ..)) _
  let F : Triple →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨_,c⟩ (1+1)
    fun z w => (dist_le_norm_add_norm _ _).trans (add_le_add (b z) (b w))
  let μ := fun {d : ℝ≥0} (h : 1 < (d:ℝ)) (x : Price) => pm (inputs h x)
  have e {d : ℝ≥0} (h : 1 < (d:ℝ)) (y : Price) (u : l ≤ y) :
      (∫ z, F z ∂((diracProba (y:ℝ)).prod ((μ h y).prod (μ h y)) : Measure Triple)) =
        meanRead d (law h y) y := by
    change (∫ z, F z ∂(Measure.dirac (y:ℝ)).prod
      ((inputs h y).law.prod (inputs h y).law)) = _
    rw [Measure.dirac_prod,integral_map (by fun_prop) F.continuous.aestronglyMeasurable]
    change (∫ z, LogInsert.Segment.read (max l (y:ℝ)) z ∂(inputs h y).law.prod
      (inputs h y).law) = _
    rw [max_eq_right u]
    rfl
  have T := (ProbabilityMeasure.continuous_prod.tendsto _).comp
    (((continuous_diracProba.tendsto _).comp P).prodMk_nhds
      ((ProbabilityMeasure.continuous_prod.tendsto _).comp (I.prodMk_nhds I)))
  rw [← e hd x (half_lt_self x.2.1).le]
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp T F).congr' ?_
  filter_upwards [P.eventually (lt_mem_nhds (half_lt_self x.2.1))] with n h using e _ _ h.le

variable {μ : ℝ≥0 → Measure ℂ} [∀ d, IsProbabilityMeasure (μ d)]
  (hμ : ∀ d : ℝ≥0, 1 < (d:ℝ) → ModelEdge.Weak d (μ d))
include hd hD L hμ

theorem moving_interior {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) {p : ℕ → ℝ}
    (h : ∀ n, p n ∈ Ioo (0:ℝ) 1) (P : Tendsto p atTop (𝓝 q)) :
    Tendsto (fun n => MatrixEdge.radial (D n) (μ (D n)) (p n)) atTop
      (𝓝 (MatrixEdge.radial d (μ d) q)) := by
  have E {d : ℝ≥0} (hd : 1 < (d:ℝ)) {q : ℝ} (h : q ∈ Ioo (0:ℝ) 1) :
      MatrixEdge.radial d (μ d) q = meanRead d (law hd ⟨q,h⟩) q :=
    matches_radial hd (hμ d hd) ⟨q,h⟩
  rw [E hd hq]
  exact (moving_read hd hD L ⟨q,hq⟩ (y := fun n => ⟨p n,h n⟩) P).congr
    fun n => (E (hD n) (h n)).symm

theorem moving_radial {q : ℝ} (hq : 0 < q) {p : ℕ → ℝ} (P : Tendsto p atTop (𝓝 q)) :
    Tendsto (fun n => MatrixEdge.radial (D n) (μ (D n)) (p n)) atTop
      (𝓝 (MatrixEdge.radial d (μ d) q)) := by
  by_cases j : q < 1
  · obtain ⟨N,u⟩ := eventually_atTop.1 (P.eventually (Ioo_mem_nhds hq j))
    rw [← tendsto_add_atTop_iff_nat N]
    exact moving_interior hd (fun n => hD (n+N)) (L.comp (tendsto_add_atTop_nat N)) hμ ⟨hq,j⟩
      (fun n => u (n+N) (by omega)) (P.comp (tendsto_add_atTop_nat N))
  have e : ∀ (d : ℝ≥0), 1 < (d:ℝ) → ∀ y ≥ 1, MatrixEdge.radial d (μ d) y = 1 :=
    fun d h => (model_taylor (MatrixEdge.model h (hμ d h)) h).1
  rw [e d hd _ (le_of_not_gt j)]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have V := (Flow.radial_continuous hd (hμ d hd) zero_lt_one).tendsto
    rw [e d hd 1 le_rfl] at V
    obtain ⟨r,hr,ar⟩ := ((show ∀ᶠ r in 𝓝[<] (1:ℝ), r ∈ Ioo (0:ℝ) 1 from
      Ioo_mem_nhdsLT zero_lt_one).and
      ((V.eventually (lt_mem_nhds ha)).filter_mono nhdsWithin_le_nhds)).exists
    have U := moving_interior hd hD L hμ hr (fun _ => hr) tendsto_const_nhds
    filter_upwards [U.eventually (lt_mem_nhds ar),P.eventually
      (lt_mem_nhds (hr.2.trans_le (le_of_not_gt j)))] with n i k
    exact i.trans_le ((MatrixEdge.model (hD n) (hμ _ (hD n))).mono k.le)
  · intro a ha
    refine .of_forall fun n => lt_of_le_of_lt ?_ ha
    have l := (MatrixEdge.model (hD n) (hμ _ (hD n))).mono (le_max_left (p n) 1)
    exact l.trans_eq (e _ (hD n) _ (le_max_right ..))

end SparseLaw.Slope.Survival
