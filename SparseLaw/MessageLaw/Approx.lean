module

public import SparseLaw.MessageLaw.ApproxConditional

@[expose] public section


open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

noncomputable section
namespace SparseLaw.MessageLaw
open Stationary.Tree PoissonMoments

variable {d : ℝ≥0} {M : ℝ}

private theorem compare_counts (hd : 1 < (d : ℝ)) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 * (d : ℝ) ≤ n → ∀ F G : ℕ → ℝ, ∀ a : ℝ,
      HasSum (fun k => poissonWeight d k * G k) a →
      (∀ k : ℕ, |F k| ≤ B*(1+(k:ℝ))^2 ∧
        |F k - G k| ≤ (k:ℝ)*(1/n) * (B*(1+(k:ℝ))^2)) →
      |(∑ k ∈ range (n+1), binWeight d n k * F k) - a| ≤ C/n := by
  obtain ⟨A, hA, ha⟩ := bin_error hd 2
  let W := fun k : ℕ => poissonWeight d k * (1+(k:ℝ))^3
  have sw : Summable W := summable_poisson_poly d 3
  have nw : 0 ≤ ∑' k, W k := tsum_nonneg fun k =>
    mul_nonneg poissonWeight_nonneg (by positivity)
  refine ⟨B*A + B*(∑' k, W k), by positivity, fun n hn F G a hg h => ?_⟩
  have b := ha n hn (fun k => F k / B) fun k => by
    rw [abs_div, abs_of_pos hB, div_le_iff₀ hB, mul_comm]
    exact (h k).1
  simp only [← mul_div_assoc, ← sum_div, tsum_div_const, ← sub_div, abs_div,
    abs_of_pos hB, div_le_iff₀ hB] at b
  have sf : Summable (fun k => poissonWeight d k * F k) := by
    refine Summable.of_norm_bounded ((summable_poisson_poly d 2).mul_left B) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg poissonWeight_nonneg, mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (h k).1 poissonWeight_nonneg
  have se := sf.sub hg.summable
  refine (abs_sub_le _ (∑' k, poissonWeight d k * F k) _).trans ?_
  rw [add_div, mul_div_right_comm B A]
  refine add_le_add (b.trans_eq (by ring)) ?_
  rw [← hg.tsum_eq, ← sf.tsum_sub hg.summable, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm se.norm).trans ?_
  refine (se.norm.tsum_le_tsum (fun k => ?_) (sw.mul_left (B/n))).trans_eq ?_
  · simp only [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg poissonWeight_nonneg]
    refine (mul_le_mul_of_nonneg_left (h k).2 poissonWeight_nonneg).trans ?_
    have pw : 0 ≤ poissonWeight d k := poissonWeight_nonneg
    calc
      _ ≤ poissonWeight d k * ((1+(k:ℝ))*(1/n) * (B*(1+(k:ℝ))^2)) := by
        gcongr
        linarith
      _ = _ := by unfold W; ring
  · rw [tsum_mul_left, div_mul_eq_mul_div]

/-- One list of rounded stationary marks approximates the stationary input,
uniformly for tests with quadratic growth and linearly growing slope. -/
theorem stationary_list_error (hd : 1 < (d : ℝ)) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 * (d : ℝ) ≤ n → ∀ q v : ℝ, 0 < q → 0 < v → v ≤ 1 →
      (∫ w, stationary d q v w ^ 2 ∂poisson d) ≤ M →
      ∀ L : ListParams n, L.d = (d : ℝ) → L.v = v →
      ∀ (P : FiniteLaw) (r : ℝ → ℝ), Measurable r → (Set.range r).Finite →
      (∀ x, 0 ≤ r x) →
      (∀ᵐ w ∂poisson d, r (stationary d q v w) ≤ stationary d q v w ∧
        stationary d q v w ≤ r (stationary d q v w) + 1/n) →
      (∀ g : ℝ → ℝ, (∫ w, g (r (stationary d q v w)) ∂poisson d) = P.E g) →
      ∀ f : ℝ → ℝ, Measurable f → (∀ x, 0 ≤ x → |f x| ≤ 1+x^2) →
      (∀ x y, 0 ≤ x → 0 ≤ y → |f x - f y| ≤ (1+x+y)*|x-y|) →
      |(L.list (fun _ => P)).E f - ∫ w, f ((inputs d q v).V w) ∂poisson d| ≤ C/n := by
  obtain ⟨K, hK, hk⟩ := compare_counts hd (by positivity : 0 < 4+2*M)
  refine ⟨K, hK, fun n hn q v hq hv hv' mx L ld lv P r mr fr nr er e f mf hf lip => ?_⟩
  have hd0 := zero_lt_one.trans hd
  obtain ⟨ms, F, _⟩ := stationary_spec hd0 hq hv
  have S := (root_step d v ms).2
  have law := inputs_law hd0 hq hv
  have ix : Integrable (fun w => stationary d q v w ^ 2) (poisson d) :=
    (law.power hq hv 2).congr ((stationary_eq hd0 hq hv).symm.mono fun _ h =>
      congrArg (· ^ 2) h)
  have nn : ∀ᵐ w ∂poisson d, 0 ≤ stationary d q v w := ae_of_ae_map ms.aemeasurable F.nonneg
  have mv : Measurable (inputs d q v).V := measurable_branchInput d v ms true
  have iv : Integrable (fun w => f ((inputs d q v).V w)) (poisson d) := by
    refine ((integrable_const (1:ℝ)).add (law.moments hd0 hq hv).two.int).mono'
      (mf.comp mv).aestronglyMeasurable ?_
    filter_upwards [S.ge nn] with w hw
    exact (Real.norm_eq_abs _).trans_le (hf _ (hv.le.trans hw.2))
  have hs := S.mix.hasSum_integral mv.aemeasurable
    (fun i => (S.measurable i).aemeasurable) mf iv
  let Y := fun i w => r ((inputs d q v).child i w)
  obtain ⟨my, iy, fy, ey, _, _, diff⟩ := rounded_children hd0 hq hv mr fr er e
  have hy (i) : ∀ᵐ w ∂poisson d, 0 ≤ Y i w ∧ Y i w ≤ (inputs d q v).child i w := by
    have le := (S.children i).symm.ae_snd (p := fun x => r x ≤ x)
      (measurableSet_le mr measurable_id) (er.mono fun _ h => h.1)
    exact le.mono fun _ h => ⟨nr _, h⟩
  rw [L.E_list_binomial ld]
  simp only [L.E_nsmul_input ld P Y my iy fy ey _ f mf]
  simp only [lv]
  refine hk n hn _ _ _ hs fun k => ?_
  refine conditional_tests S hd hv hv' hM ix mx my hy k (t := (k:ℝ)*(1/n)) (by positivity) ?_ mf hf lip
  exact diff.mono fun _ h => (h k v).trans (div_le_self (by positivity) hd.le)

end SparseLaw.MessageLaw
