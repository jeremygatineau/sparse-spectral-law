module

public import SparseLaw.Slope.BranchInverse
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # A fixed positive weight for the derivative equation -/
open MeasureTheory Set Filter Topology Real
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Branch
variable {Ω : Type} [MeasurableSpace Ω] (P : Branch Ω)

structure Harmonic where
  H : Test
  pos : ∀ u, 0 < H u
  eq : ∀ u, P.K H u = H u
  strict : ∀ u, P.J H u < H u

lemma J_cont (f : Test) : Continuous (P.J f) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  unfold J
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
    (.of_forall fun v => (P.J_int f v).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · refine .of_forall fun v => ?_
    filter_upwards [P.regular] with z h
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (h.2 v).2.2.1)).trans
      (f.norm_coe_le_norm _)
  filter_upwards [P.regular] with z h
  exact ((h.2 u).2.1.continuousAt.tendsto.pow 2).mul
    (f.continuous.continuousAt.tendsto.comp (h.2 u).1.continuousAt.tendsto)

lemma J_le (f : Test) (hf : ∀ v, 0 ≤ f v) (u : ℝ) : P.J f u ≤ P.K f u := by
  exact integral_mono_ae (P.J_int _ _) (P.K_int _ _) ((P.square_le u).mono
    fun z h => mul_le_mul_of_nonneg_right h (hf _))

lemma K_le (f : Test) (u : ℝ) : P.K f u ≤ P.mass * ‖f‖ := by
  refine (le_abs_self _).trans (P.estimate (P.K_int f u) ?_)
  filter_upwards [P.regular] with z h
  rw [Real.norm_eq_abs,abs_mul,abs_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (h.2 u).2.2.1).trans (f.norm_coe_le_norm _)

lemma J_add (H W : Test) (b u : ℝ) :
    P.J (H + b • W : Test) u = P.J H u + b * P.J W u := by
  unfold J
  rw [← integral_const_mul,← integral_add (P.J_int H u) ((P.J_int W u).const_mul b)]
  exact integral_congr_ae (.of_forall fun z => by simp [mul_add,mul_left_comm])

/-- Combine the compact strict loss and the drift at the two ends. -/
theorem loss_weight (D : P.Drift) (F : P.Harmonic) :
    ∃ A : P.Loss, ∃ b > (0:ℝ), A.w = F.H + b • D.W := by
  obtain ⟨v,hv,m⟩ := D.compact.exists_isMinOn D.ne
    (F.H.continuous.sub (P.J_cont F.H)).continuousOn
  let s := F.H v - P.J F.H v
  have sp : 0 < s := sub_pos.mpr (F.strict _)
  let b := (s/2) / (P.mass*‖D.W‖+1)
  have p : 0 < P.mass*‖D.W‖+1 := add_pos_of_nonneg_of_pos
    (mul_nonneg P.mass_nn (norm_nonneg _)) one_pos
  have bp : 0 < b := div_pos (half_pos sp) p
  have e : b*(P.mass*‖D.W‖+1) = s/2 := div_mul_cancel₀ _ p.ne'
  let δ := min (s/2) (b*D.δ)
  refine ⟨⟨F.H+b • D.W,b,δ,bp,lt_min (half_pos sp) (mul_pos bp D.pos),?_,?_⟩,b,bp,rfl⟩
  · intro u
    change b ≤ F.H u + b * D.W u
    exact le_add_of_nonneg_of_le (F.pos u).le (le_mul_of_one_le_right bp.le (D.lo _))
  intro u
  rw [P.J_add]
  change _ ≤ F.H u + b * D.W u - δ
  have h := P.J_le D.W (fun v => zero_le_one.trans (D.lo _)) u
  by_cases i : u ∈ D.I
  · have j : s ≤ F.H u - P.J F.H u := m i
    have l : δ ≤ s/2 := min_le_left _ _
    linarith only [j,l,e,bp,mul_le_mul_of_nonneg_left (h.trans (P.K_le _ _)) bp.le,
      mul_le_mul_of_nonneg_left (D.lo u) bp.le]
  · have l : δ ≤ b*D.δ := min_le_right _ _
    linarith only [F.strict u,l,mul_le_mul_of_nonneg_left (h.trans (D.loss u i)) bp.le]

theorem loss (D : P.Drift) (F : P.Harmonic) : Nonempty P.Loss :=
  (P.loss_weight D F).nonempty

end SparseLaw.Slope.LogInsert.Branch
