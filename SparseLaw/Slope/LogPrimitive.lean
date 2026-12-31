module

public import SparseLaw.Slope.PairInsertion

@[expose] public section


/-! # Centering each inserted primitive at log mark zero

Only the difference is integrated. It is dominated by twice the
test norm times the absolute inserted log, even after clipping.
There is no integrability assumption on the residual sums.
-/
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert

def anti (k : Test) (x : ℝ) := ∫ t in (0:ℝ)..x, k t
@[simp] lemma anti_zero (k : Test) : anti k 0 = 0 := by simp [anti]
lemma anti_deriv (k : Test) (x : ℝ) : HasDerivAt (anti k) (k x) x :=
  intervalIntegral.integral_hasDerivAt_right (k.continuous.intervalIntegrable _ _)
      k.continuous.stronglyMeasurable.stronglyMeasurableAtFilter k.continuous.continuousAt
lemma anti_cont (k : Test) : Continuous (anti k) := continuous_iff_continuousAt.mpr fun x =>
  (anti_deriv k x).continuousAt

lemma diff_bound {f g : ℝ → ℝ} {K : ℝ≥0} (h : ∀ x, HasDerivAt f (g x) x)
    (b : ∀ x, |g x| ≤ K) (x y : ℝ) : |f x - f y| ≤ K*|x-y| := by
  have l : LipschitzWith K f := by
    apply lipschitzWith_of_nnNorm_deriv_le fun z => (h z).differentiableAt
    intro z
    rw [(h z).deriv]
    exact_mod_cast b z
  simpa only [Real.dist_eq] using l.dist_le_mul x y

def clip (n : ℕ) (x : ℝ) := max (min x (n:ℝ)) (-(n:ℝ))
lemma clip_le (n : ℕ) (x : ℝ) : |clip n x| ≤ (n:ℝ) :=
  abs_le.mpr ⟨le_max_right ..,max_le (min_le_right ..) (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
lemma clip_lip (n : ℕ) (x y : ℝ) : |clip n x-clip n y| ≤ |x-y| :=
  (abs_max_sub_max_le_abs _ _ _).trans (by simpa using abs_min_sub_min_le_max x (n:ℝ) y n)
lemma clip_limit (x : ℝ) : Tendsto (fun n => clip n x) atTop (𝓝 x) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with n hn
  obtain ⟨l,r⟩ := abs_le.mp hn
  simp [clip,min_eq_left r,max_eq_left l]

namespace Probe
variable {b : Base} (P : Probe b)

def diff (F : ℝ → ℝ) (x : ℝ) (z : ℝ × ℝ) :=
  (P.d:ℝ)*((F (P.x (exp x) z) - F (P.x (exp 0) z)) +
           (F (P.y (exp x) z) - F (P.y (exp 0) z)))

lemma mdiff {F : ℝ → ℝ} (m : Measurable F) (u : ℝ) : Measurable (P.diff F u) :=
  measurable_const.mul (((m.comp (P.mx _)).sub (m.comp (P.mx _))).add
    ((m.comp (P.my _)).sub (m.comp (P.my _))))

lemma diff_est {F : ℝ → ℝ} (k : Test)
    (l : ∀ x y, |F x-F y| ≤ |anti k x-anti k y|) (u : ℝ) :
    ∀ᵐ z ∂P.pair, ‖P.diff F u z‖ ≤ 2*P.d*‖k‖*|u| := by
  filter_upwards [P.nn] with z hz
  have i : ∀ x y, |F x-F y| ≤ ‖k‖*|x-y| :=
    fun x y => (l x y).trans (diff_bound (K := ‖k‖₊) (anti_deriv k) (fun _ => k.norm_coe_le_norm _) _ _)
  have h (x : ℝ) := log_derivatives P.dp P.hq zero_le_one hz.1 hz.2 x one_pos
  simp only [one_mul] at h
  have r (x : ℝ) := P.weight (exp_pos x) hz
  have a : |P.x (exp u) z - P.x (exp 0) z| ≤ 1*|u-0| :=
    diff_bound (K := 1) (fun v => (h v).1) (fun v => by
      change |P.c (exp v) z| ≤ (1:ℝ)
      obtain ⟨i,j,w⟩ := r v
      rw [abs_of_nonneg i]; linarith) u 0
  have v : |P.y (exp u) z - P.y (exp 0) z| ≤ 1*|u-0| :=
    diff_bound (K := 1) (fun v => (h v).2.1) (fun v => by
      change |-P.r (exp v) z| ≤ (1:ℝ)
      obtain ⟨i,j,w⟩ := r v
      rw [abs_neg,abs_of_nonneg j]; linarith) u 0
  rw [Real.norm_eq_abs,diff,abs_mul,abs_of_pos P.dp]
  simp only [one_mul,sub_zero] at a v
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add ((i _ _).trans (mul_le_mul_of_nonneg_left a (norm_nonneg _)))
      ((i _ _).trans (mul_le_mul_of_nonneg_left v (norm_nonneg _))))) P.dp.le).trans_eq ?_
  ring

lemma diff_deriv (k : Test) (u : ℝ) {z : ℝ × ℝ} (hz : 0 ≤ z.1 ∧ 0 ≤ z.2) :
    HasDerivAt (fun v => P.diff (anti k) v z) (P.test k (exp u) z) u := by
  obtain ⟨a,j,_⟩ := log_derivatives P.dp P.hq zero_le_one hz.1 hz.2 u one_pos
  simp only [one_mul] at a j
  refine (((((anti_deriv k _).comp u a).sub_const _).add
    (((anti_deriv k _).comp u j).sub_const _)).const_mul (P.d:ℝ)).congr_deriv ?_
  simp only [test,c,r,x,y,plus,minus]
  ring

lemma mean_diff (k : C1) (u : ℝ) :
    (∫ z, P.diff (anti k.val) u z ∂P.pair) = anti (P.operator k).val u := by
  let F := fun v => ∫ z, P.diff (anti k.val) v z ∂P.pair
  have i v : Measurable (P.diff (anti k.val) v) := P.mdiff (anti_cont _).measurable _
  have d v : HasDerivAt F ((P.operator k).val v) v := by
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := P.diff (anti k.val)) (F' := fun t => P.test k.val (exp t))
      (s := univ) (x₀ := v) (bound := fun _ => (P.d:ℝ)*‖k.val‖) univ_mem
      (.of_forall fun t => (i t).aestronglyMeasurable)
      (.of_bound (i v).aestronglyMeasurable _ (P.diff_est _ (fun _ _ => le_rfl) v))
      (P.mtest _ _).aestronglyMeasurable (P.nn.mono fun _ h t _ => P.test_bound _ (exp_pos t) h)
      (integrable_const _) (P.nn.mono fun _ h t _ => P.diff_deriv _ t h)).2
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := u)
    (fun x _ => d x) ((P.operator k).val.continuous.intervalIntegrable _ _)
  have v : F 0 = 0 := by simp [F,diff]
  rw [v,sub_zero] at e
  exact e.symm

end Probe
end SparseLaw.Slope.LogInsert
