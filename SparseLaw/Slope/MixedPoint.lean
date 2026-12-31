module

public import SparseLaw.Slope.PrimitiveMaps
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section


/-! # Log translations in the completed law spaces

The last bounded derivative of the primitive controls convergence of
the preceding difference quotient uniformly on the test ball. -/
open Set Filter Topology Real
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Weak

variable {n i : ℕ}

private lemma scalar_error {F G : ℝ → ℝ} (d : ∀ x, HasDerivAt F (G x) x)
    (l : ∀ u v, |G u - G v| ≤ |u-v|) {x y : ℝ} (h : y ≠ x) :
    |slope F x y - G x| ≤ |y-x| := by
  have c : Continuous F := continuous_iff_continuousAt.mpr fun u => (d u).continuousAt
  rcases lt_or_gt_of_ne h with p | p
  · obtain ⟨z,⟨a,b⟩,e⟩ := exists_hasDerivAt_eq_slope F G p c.continuousOn fun u _ => d u
    rw [slope_comm,slope_def_field,← e]
    exact (l z x).trans (by rw [abs_of_neg (sub_neg.mpr b),abs_of_neg (sub_neg.mpr p)]; linarith)
  obtain ⟨z,⟨a,b⟩,e⟩ := exists_hasDerivAt_eq_slope F G p c.continuousOn fun u _ => d u
  rw [slope_def_field,← e]
  exact (l z x).trans (by rw [abs_of_pos (sub_pos.mpr a),abs_of_pos (sub_pos.mpr p)]; linarith)

private theorem lift_deriv (F : ℝ → Law n) (G : ℝ → Samples n)
    (d : ∀ f x, HasDerivAt (fun u => eval f (F u)) (G x f) x)
    (l : ∀ f u v, |G u f - G v f| ≤ |u-v|) (x : ℝ) :
    ∃ v : Law n, HasDerivAt F v x ∧ ∀ f, eval f v = G x f := by
  have e (y : ℝ) (h : y ≠ x) : ‖(slope F x y).val - G x‖ ≤ |y-x| := by
    apply (BoundedContinuousFunction.norm_le (abs_nonneg _)).mpr
    intro f
    change |eval f (slope F x y) - G x f| ≤ _
    rw [slope_def_module,map_smul,map_sub]
    simpa only [slope_def_module] using scalar_error (F := fun u => eval f (F u))
      (G := fun u => G u f) (d f) (l f) h
  have t : Tendsto (fun y => (slope F x y).val) (𝓝[≠] x) (𝓝 (G x)) := by
    refine Metric.tendsto_nhds.mpr fun ε p => ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x p)]
      with y h b
    rw [dist_eq_norm]
    exact (e y h).trans_lt (by simpa [Metric.mem_ball,Real.dist_eq] using b)
  have m := (closed n).mem_of_tendsto t (.of_forall fun y => (slope F x y).property)
  let v : Law n := show ↥(space n) from ⟨G x,m⟩
  refine ⟨v,hasDerivAt_iff_tendsto_slope.mpr ?_,fun _ => rfl⟩
  exact Metric.tendsto_nhds.mpr fun ε p => Metric.tendsto_nhds.mp t ε p

private lemma jet_bound (f : UnitTest n) (h : i ≤ n) :
    SmoothBound 1 (iteratedDeriv i f.k.val) 1 := by
  have aux (g : ℝ → ℝ) (k : ℕ) (b : SmoothBound (k+1) g 1) :
      SmoothBound 1 (iteratedDeriv k g) 1 := by
    induction k generalizing g with
    | zero => simpa using b
    | succ k ih => rw [iteratedDeriv_succ']; exact ih _ b.prime
  exact aux _ i (f.unit.restrict (Nat.succ_le_succ h))

private def values (h : i ≤ n) (x : ℝ) : Samples n :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun f => iteratedDeriv i f.k.val x,continuous_of_discreteTopology⟩ (1+1) fun f g =>
      (dist_le_norm_add_norm _ _).trans (add_le_add ((jet_bound f h).val x) ((jet_bound g h).val x))

theorem point_deriv (h : i ≤ n) (x : ℝ) :
    HasDerivAt (iteratedDeriv i (point n)) (iteratedDeriv (i+1) (point n) x) x ∧
    ∀ f : UnitTest n, eval f (iteratedDeriv (i+1) (point n) x) = iteratedDeriv i f.k.val x := by
  have step (j : ℕ) (p : j ≤ n) (d : ∀ f : UnitTest n, ∀ y, HasDerivAt
      (fun u => eval f (iteratedDeriv j (point n) u)) (values p y f) y) (z : ℝ) :
      HasDerivAt (iteratedDeriv j (point n)) (iteratedDeriv (j+1) (point n) z) z ∧
      ∀ f : UnitTest n, eval f (iteratedDeriv (j+1) (point n) z) = iteratedDeriv j f.k.val z := by
    have l (f : UnitTest n) (u v : ℝ) : |values p u f-values p v f| ≤ |u-v| := by
      have b := jet_bound f p
      simpa only [NNReal.coe_one,one_mul] using! diff_bound (K := 1) b.diff b.prime.val u v
    obtain ⟨v,dv,e⟩ := lift_deriv _ _ d l z
    rw [iteratedDeriv_succ,dv.deriv]
    exact ⟨dv,e⟩
  induction i generalizing x with
  | zero =>
    refine step 0 h ?_ x
    intro f y
    simp only [iteratedDeriv_zero,eval_point]
    change HasDerivAt _ (iteratedDeriv 0 f.k.val y) y
    rw [iteratedDeriv_zero]
    exact anti_deriv f.k.val y
  | succ k ih =>
    refine step (k+1) h ?_ x
    intro f y
    have e (z : ℝ) := (ih (by omega) z).2 f
    simp only [e]
    change HasDerivAt _ (iteratedDeriv (k+1) f.k.val y) y
    rw [iteratedDeriv_succ]
    exact (jet_bound f (show k ≤ n by omega)).diff y

lemma point_deriv_norm (h : i ≤ n) (x : ℝ) :
    ‖iteratedDeriv (i+1) (point n) x‖ ≤ 1 := by
  apply norm_le zero_le_one
  intro f
  rw [(point_deriv h x).2 f]
  exact (jet_bound f h).val x

lemma point_jet_cont (h : i ≤ n+1) : Continuous (iteratedDeriv i (point n)) := by
  cases i with
  | zero => simpa using point_cont n
  | succ i =>
    have p : i ≤ n := by omega
    apply LipschitzWith.continuous (K := 1)
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm,Real.dist_eq,NNReal.coe_one,one_mul]
    apply norm_le (abs_nonneg _)
    intro f
    rw [map_sub,(point_deriv p x).2 f,(point_deriv p y).2 f]
    have b := jet_bound f p
    simpa only [NNReal.coe_one,one_mul,Real.norm_eq_abs] using diff_bound (K := 1) b.diff b.prime.val x y

end SparseLaw.Slope.LogInsert.Weak

end

/-! # Random affine shifts of log messages

All positive derivatives are controlled by the corresponding absolute
moment of the speed. Only the zeroth term needs the log moment. -/
open MeasureTheory Set Filter Topology Real
noncomputable section
namespace SparseLaw.Slope.LogInsert.Weak
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {u v : Ω → ℝ} {n i : ℕ}

def affineJet (n i : ℕ) (u v : Ω → ℝ) (x : ℝ) (z : Ω) : Law n :=
  v z ^ i • iteratedDeriv i (point n) (x * v z + u z)

lemma affine_meas (p : i ≤ n+1) (a : Measurable u) (b : Measurable v) (x : ℝ) :
    StronglyMeasurable (affineJet n i u v x) :=
  (b.pow_const i).stronglyMeasurable.smul ((point_jet_cont p).stronglyMeasurable.comp_measurable
    ((measurable_const.mul b).add a))

omit [MeasurableSpace Ω] in
lemma affine_bound (p : i ≤ n) (u v : Ω → ℝ) (x : ℝ) (z : Ω) :
    ‖affineJet n (i+1) u v x z‖ ≤ |v z|^(i+1) := by
  rw [affineJet,norm_smul,Real.norm_eq_abs,abs_pow]
  exact mul_le_of_le_one_right (by positivity) (point_deriv_norm p _)

omit [MeasurableSpace Ω] in
lemma affine_deriv (p : i ≤ n) (u v : Ω → ℝ) (x : ℝ) (z : Ω) :
    HasDerivAt (fun y => affineJet n i u v y z) (affineJet n (i+1) u v x z) x := by
  have d : HasDerivAt (fun y => y * v z + u z) (v z) x := by
    simpa using ((hasDerivAt_id' x).mul_const (v z)).add_const (u z)
  have e := ((point_deriv p _).1.scomp x d).const_smul (v z ^ i)
  rw [smul_smul,← pow_succ] at e
  exact e

theorem affine_response (p : i ≤ n) (a : Measurable u) (b : Measurable v)
    (m : Integrable (fun z => |v z|^(i+1)) μ) (x : ℝ)
    (q : Integrable (affineJet n i u v x) μ) :
    Integrable (affineJet n (i+1) u v x) μ ∧
    HasDerivAt (fun y => ∫ z, affineJet n i u v y z ∂μ)
      (∫ z, affineJet n (i+1) u v x z ∂μ) x :=
  hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := affineJet n i u v)
    (F' := affineJet n (i+1) u v) (s := univ) univ_mem
    (.of_forall fun y => (affine_meas (by omega) a b y).aestronglyMeasurable) q
    (affine_meas (by omega) a b x).aestronglyMeasurable
    (.of_forall fun z y _ => affine_bound p u v y z) m
    (.of_forall fun z y _ => affine_deriv p u v y z)

theorem affine_explicit (p : i ≤ n+1) (a : Measurable u) (b : Measurable v)
    (l : Integrable u μ) (r : Integrable v μ)
    (m : ∀ j : ℕ, j ≤ i → Integrable (fun z => |v z|^j) μ) (x : ℝ) :
    Integrable (affineJet n i u v x) μ ∧
    iteratedDeriv i (fun y => ∫ z, point n (y * v z + u z) ∂μ) x =
      ∫ z, affineJet n i u v x z ∂μ := by
  induction i generalizing x with
  | zero =>
    have e : affineJet n 0 u v x = fun z => point n (x*v z+u z) := by
      funext z; simp [affineJet]
    rw [e,iteratedDeriv_zero]
    refine ⟨((r.const_mul x).add l).abs.mono' ?_ (.of_forall fun _ => point_norm _ _),rfl⟩
    exact (point_cont n).stronglyMeasurable.comp_measurable
      ((measurable_const.mul b).add a) |>.aestronglyMeasurable
  | succ i ih =>
    have e := ih (by omega) (fun j h => m j (by omega))
    have d := affine_response (show i ≤ n by omega) a b (m _ le_rfl) x (e x).1
    rw [iteratedDeriv_succ,funext fun y => (e y).2]
    exact ⟨d.1,d.2.deriv⟩

end SparseLaw.Slope.LogInsert.Weak

end
