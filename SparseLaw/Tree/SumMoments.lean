module

public import SparseLaw.Tree.Mixture
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! The normalized Poisson sum in L^p, for even p.

Let V = d⁻¹ Σ_{i<n} Xᵢ with n ~ Poisson(d) and iid copies Xᵢ of Y. Then ‖V‖_p ≤ C ‖Y‖_p for every p
(`sum_lp`). For centred Y the constant improves (`sum_lp_centered`): with p = k + 2 even,

  ‖V‖_p ≤ d^(1/p - 1) ‖Y‖_p + C ‖Y‖_{p-2}.

Expand E (Σ Xᵢ)^p. The n diagonal terms contribute n E Y^p, hence d^(1-p) E Y^p after averaging over
n. In all other terms the factor E Y vanishes or every exponent is at most p - 2. So only the lower
norm enters there, and the first constant is sharp. `Tree/MomentNorm` builds on this estimate. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace SparseLaw.AmplitudeEdge
open PoissonMoments Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### Integer moments and `lpNorm` -/

/-- The lpNorm at a positive natural exponent, as an integral. -/
lemma lpNorm_pow {f : Ω → ℝ} {p : ℕ} (hp : p ≠ 0) (hf : AEStronglyMeasurable f μ) :
    lpNorm f p μ ^ p = ∫ w, |f w| ^ p ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hp) (by simp) hf]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs]
  exact Real.rpow_inv_natCast_pow (integral_nonneg fun _ => by positivity) hp

/-- Membership in L^p from an integrable pth power. -/
lemma memLp_of_pow {f : Ω → ℝ} {p : ℕ} (hp : p ≠ 0) (hf : Measurable f)
    (h : Integrable (fun w => |f w|^p) μ) : MemLp f p μ := by
  refine (integrable_norm_rpow_iff hf.aestronglyMeasurable (by exact_mod_cast hp) (by simp)).mp ?_
  simpa using h

variable [IsProbabilityMeasure μ]

/-- Lower integer powers of an L^p function are integrable. -/
lemma integrable_pow_of_memLp {f : Ω → ℝ} {p j : ℕ} (h : MemLp f p μ) (hj : j ≤ p) :
    Integrable (fun w => f w ^ j) μ := by
  have hm : MemLp f j μ := h.mono_exponent (by exact_mod_cast hj)
  refine hm.integrable_norm_pow'.mono' (h.aestronglyMeasurable.pow j) (.of_forall fun w => ?_)
  simp [norm_pow]

/-- On a probability space the norms increase with the exponent. -/
lemma lpNorm_mono_nat {f : Ω → ℝ} {p r : ℕ} (hpr : p ≤ r) (h : MemLp f r μ) :
    lpNorm f p μ ≤ lpNorm f r μ :=
  ENNReal.toReal_mono h.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hpr))

/-- The jth moment is at most the jth power of a higher norm. -/
lemma abs_moment_le {f : Ω → ℝ} {p j : ℕ} (h : MemLp f p μ) (hj : j ≤ p) :
    |∫ w, f w ^ j ∂μ| ≤ lpNorm f p μ ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  calc |∫ w, f w ^ j ∂μ| ≤ ∫ w, |f w ^ j| ∂μ := abs_integral_le_integral_abs
    _ = lpNorm f j μ ^ j := by
      rw [lpNorm_pow hj0.ne' h.aestronglyMeasurable]; simp only [abs_pow]
    _ ≤ _ := pow_le_pow_left₀ lpNorm_nonneg (lpNorm_mono_nat hj h) j

/-! ### A fixed number of children -/

variable {X : ℕ → Ω → ℝ} {V Y : Ω → ℝ}

section
omit [IsProbabilityMeasure μ]
variable (copies : ∀ i, IdentDistrib (X i) Y μ μ) {p : ℕ} (hY : MemLp Y p μ)
include copies hY

private lemma memLp_sum (n : ℕ) : MemLp (fun w => ∑ i ∈ range n, X i w) p μ :=
  memLp_finsetSum _ fun i _ => (copies i).memLp_iff.mpr hY

private lemma lpNorm_sum (hp : 1 ≤ p) (n : ℕ) :
    lpNorm (fun w => ∑ i ∈ range n, X i w) p μ ≤ n * lpNorm Y p μ := by
  have h := lpNorm_sum_le (s := range n) (fun i _ => (copies i).memLp_iff.mpr hY)
    (show (1:ENNReal) ≤ p by exact_mod_cast hp)
  have e (i : ℕ) : lpNorm (X i) p μ = lpNorm Y p μ :=
    congrArg ENNReal.toReal ((copies i).eLpNorm_eq _)
  simp only [e, sum_const, card_range, nsmul_eq_mul] at h
  convert h using 2
  ext w; simp

end

/-- The sum of n iid centred variables at the even order p = k + 2. The induction adds one variable
D to the sum T. In the binomial expansion of E (T + D)^p the terms j = 0 and j = p are kept, the
terms j = 1 and j = p - 1 vanish, and the others are bounded by the norms of order k. -/
theorem fixed_even {k : ℕ} (hX : ∀ i, Measurable (X i)) (ind : iIndepFun X μ)
    (copies : ∀ i, IdentDistrib (X i) Y μ μ) (hY : MemLp Y (k+2 : ℕ) μ) (hz : ∫ w, Y w ∂μ = 0)
    (n : ℕ) : (∫ w, (∑ i ∈ range n, X i w) ^ (k+2) ∂μ) ≤
      n * (∫ w, Y w ^ (k+2) ∂μ) + 2^(k+2) * (n:ℝ)^(k+3) * lpNorm Y k μ ^ (k+2) := by
  set K := lpNorm Y k μ
  have K0 : 0 ≤ K := lpNorm_nonneg
  have hY' : MemLp Y k μ := hY.mono_exponent (by exact_mod_cast (by omega : k ≤ k+2))
  induction n with
  | zero => simp
  | succ n ih =>
    let T := fun w => ∑ i ∈ range n, X i w
    have mT : MemLp T (k+2 : ℕ) μ := memLp_sum copies hY n
    have hi : IndepFun T (X n) μ := by
      convert ind.indepFun_finsetSum_of_notMem hX (s := range n) (i := n) (by simp) using 1
      ext w; simp [T]
    have zT : (∫ w, T w ∂μ) = 0 := by
      have i1 (i : ℕ) : Integrable (X i) μ := (copies i).integrable_iff.mpr
        (hY.integrable (by exact_mod_cast (by omega : 1 ≤ k+2)))
      simp only [T, integral_finsetSum _ fun i _ => i1 i, (copies _).integral_eq, hz, sum_const_zero]
    have eD (j : ℕ) : (∫ w, X n w ^ j ∂μ) = ∫ w, Y w ^ j ∂μ := ((copies n).pow (n := j)).integral_eq
    let m := fun j => (∫ w, T w ^ j ∂μ) * ∫ w, Y w ^ (k+2-j) ∂μ
    have term (j : ℕ) (hj : j ≤ k+2) : Mean μ (fun w => T w ^ j * X n w ^ (k+2-j)) (m j) :=
      Mean.mul ⟨integrable_pow_of_memLp mT hj, rfl⟩
        ⟨integrable_pow_of_memLp ((copies n).memLp_iff.mpr hY) (by omega), eD _⟩
        (hi.comp (φ := fun x => x^j) (ψ := fun x => x^(k+2-j)) (by fun_prop) (by fun_prop))
    have expand : (∫ w, (∑ i ∈ range (n+1), X i w) ^ (k+2) ∂μ) =
        ∑ j ∈ range (k+2+1), m j * ((k+2).choose j : ℝ) := by
      simp_rw [sum_range_succ (f := fun i => X i _), add_pow]
      have t (j) (hj : j ∈ range (k+2+1)) := term j (Nat.lt_succ_iff.mp (mem_range.mp hj))
      rw [integral_finsetSum _ fun j hj => (t j hj).int.mul_const _]
      exact sum_congr rfl fun j hj => by rw [integral_mul_const, (t j hj).eq]
    let B := ((n:ℝ)+1)^(k+2) * K^(k+2)
    have B0 : 0 ≤ B := by positivity
    have small (j : ℕ) (j0 : 0 < j) (hj : j < k+2) : m j ≤ B := by
      rcases eq_or_ne j 1 with rfl | j1
      · simpa [m, zT] using B0
      rcases eq_or_ne j (k+1) with rfl | jk
      · simpa [m, hz] using B0
      have TK : lpNorm T k μ ≤ (n+1) * K :=
        (lpNorm_sum copies hY' (by omega) n).trans (by gcongr; linarith)
      calc m j ≤ |∫ w, T w ^ j ∂μ| * |∫ w, Y w ^ (k+2-j) ∂μ| := (le_abs_self _).trans (abs_mul _ _).le
        _ ≤ ((n+1)*K)^j * K^(k+2-j) := by
          refine mul_le_mul ?_ (abs_moment_le hY' (by omega)) (abs_nonneg _) (by positivity)
          exact (abs_moment_le (memLp_sum copies hY' n) (by omega)).trans
            (pow_le_pow_left₀ lpNorm_nonneg TK _)
        _ = ((n:ℝ)+1)^j * K^(k+2) := by
          rw [mul_pow, mul_assoc, ← pow_add]; congr 2; omega
        _ ≤ B := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact pow_le_pow_right₀ (le_add_of_nonneg_left n.cast_nonneg) hj.le
    have bound : (∑ j ∈ range (k+2+1), m j * ((k+2).choose j : ℝ)) ≤
        ∑ j ∈ range (k+2+1), ((if j = 0 then ∫ w, Y w ^ (k+2) ∂μ else 0) +
          (if j = k+2 then ∫ w, T w ^ (k+2) ∂μ else 0) + B * ((k+2).choose j : ℝ)) := by
      refine sum_le_sum fun j hj => ?_
      rcases Nat.eq_zero_or_pos j with rfl | j0
      · simpa [m] using B0
      rcases (Nat.lt_succ_iff.mp (mem_range.mp hj)).eq_or_lt with rfl | hj
      · simpa [m] using B0
      · simpa [j0.ne', hj.ne] using
          mul_le_mul_of_nonneg_right (small j j0 hj) ((k+2).choose j).cast_nonneg
    have total : (∑ j ∈ range (k+2+1), ((k+2).choose j : ℝ)) = 2^(k+2) := by
      exact_mod_cast Nat.sum_range_choose (k+2)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, total] at bound
    simp only [sum_ite_eq', mem_range, Nat.succ_pos, Nat.lt_succ_self, ite_true] at bound
    have grow : (n:ℝ)^(k+3) + ((n:ℝ)+1)^(k+2) ≤ ((n:ℝ)+1)^(k+3) := by
      have : (n:ℝ)^(k+2) ≤ ((n:ℝ)+1)^(k+2) := by gcongr; linarith
      rw [pow_succ', pow_succ' ((n:ℝ)+1) (k+2), add_mul, one_mul]
      gcongr
    have := mul_le_mul_of_nonneg_left grow (show 0 ≤ 2^(k+2) * K^(k+2) by positivity)
    rw [expand]
    push_cast
    simp only [B, T] at bound
    linarith

/-! ### The Poisson count -/

/-- Every moment of the Poisson count is finite, since n^k ≤ k! eⁿ. -/
lemma summable_count (d : ℝ≥0) (k : ℕ) :
    Summable (fun n => poissonWeight d n * (n:ℝ)^k) := by
  refine ((Real.summable_pow_div_factorial (d * Real.exp 1)).mul_left
    (Real.exp (-d) * k.factorial)).of_nonneg_of_le
    (fun n => mul_nonneg poissonWeight_nonneg (by positivity)) fun n => ?_
  have h := (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp (n:ℝ) n.cast_nonneg k)
  rw [← mul_one (n:ℝ), Real.exp_nat_mul, mul_one] at h
  refine (mul_le_mul_of_nonneg_left h poissonWeight_nonneg).trans_eq ?_
  rw [poissonWeight, mul_pow]; ring

/-- The moment of order p of a Poisson(d) variable. -/
def countMoment (d : ℝ≥0) (p : ℕ) : ℝ := ∑' n, poissonWeight d n * (n:ℝ)^p

lemma hasSum_countMoment (d : ℝ≥0) (p : ℕ) :
    HasSum (fun n => poissonWeight d n * (n:ℝ)^p) (countMoment d p) := (summable_count d p).hasSum

lemma countMoment_nonneg (d : ℝ≥0) (p : ℕ) : 0 ≤ countMoment d p :=
  tsum_nonneg fun _ => mul_nonneg poissonWeight_nonneg (by positivity)

section
variable {d : ℝ≥0} (mix : Mixture μ d 0 V X) (hV : Measurable V) (hX : ∀ i, Measurable (X i))
include mix hV hX

omit [IsProbabilityMeasure μ] in
/-- Average a bound at fixed counts over the Poisson count. -/
private lemma mixture_pow_le {p : ℕ} {B : ℕ → ℝ} {S : ℝ}
    (hi : ∀ n, Integrable (fun w => |∑ i ∈ range n, X i w| ^ p) μ)
    (hB : ∀ n, (∫ w, |∑ i ∈ range n, X i w| ^ p ∂μ) ≤ B n)
    (hS : HasSum (fun n => poissonWeight d n * B n) S) :
    Integrable (fun w => |V w| ^ p) μ ∧ (∫ w, |V w| ^ p ∂μ) ≤ S / (d:ℝ)^p := by
  have B0 (n) : 0 ≤ poissonWeight d n * B n :=
    mul_nonneg poissonWeight_nonneg ((integral_nonneg fun _ => by positivity).trans (hB n))
  have S0 : 0 ≤ S := hS.nonneg B0
  have L : (∫⁻ w, ENNReal.ofReal (|V w|^p) ∂μ) ≤ ENNReal.ofReal (S / (d:ℝ)^p) := by
    have hS' := hS.div_const ((d:ℝ)^p)
    rw [mix.lintegral hV.aemeasurable (fun i => (hX i).aemeasurable)
        (f := fun x => ENNReal.ofReal (|x|^p)) (by fun_prop), ← hS'.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun n => div_nonneg (B0 n) (by positivity)) hS'.summable]
    refine tsum_le_tsum fun n => ?_
    rw [mul_div_assoc, ENNReal.ofReal_mul poissonWeight_nonneg]
    refine mul_le_mul_right ?_ _
    have e (w) : |input X 0 d n w|^p = |∑ i ∈ range n, X i w|^p / (d:ℝ)^p := by
      simp [input, abs_div, div_pow]
    simp only [e]
    rw [← ofReal_integral_eq_lintegral_ofReal ((hi n).div_const _)
      (.of_forall fun w => by positivity), integral_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hB n) (by positivity))
  have m : AEStronglyMeasurable (fun w => |V w|^p) μ := by fun_prop
  have nn : 0 ≤ᵐ[μ] fun w => |V w|^p := .of_forall fun _ => by positivity
  refine ⟨⟨m, (hasFiniteIntegral_iff_ofReal nn).mpr (L.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae nn m]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top L).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

variable (hd : 0 < (d:ℝ)) (copies : ∀ i, IdentDistrib (X i) Y μ μ)
include hd copies

omit [IsProbabilityMeasure μ] in
/-- The normalized Poisson sum is bounded in every L^p, with no centring. -/
theorem sum_lp {p : ℕ} (hp : p ≠ 0) (hY : MemLp Y p μ) :
    MemLp V p μ ∧ lpNorm V p μ ≤ (countMoment d p + 1) / d * lpNorm Y p μ := by
  have M0 := countMoment_nonneg d p
  have K0 : 0 ≤ lpNorm Y p μ := lpNorm_nonneg
  have mT := memLp_sum copies hY
  obtain ⟨I, E⟩ := mixture_pow_le mix hV hX (p := p)
    (B := fun n => (n:ℝ)^p * lpNorm Y p μ ^ p) (S := countMoment d p * lpNorm Y p μ ^ p)
    (fun n => by simpa using (mT n).integrable_norm_pow hp)
    (fun n => by
      rw [← lpNorm_pow hp (mT n).aestronglyMeasurable, ← mul_pow]
      exact pow_le_pow_left₀ lpNorm_nonneg
        (lpNorm_sum copies hY (Nat.one_le_iff_ne_zero.mpr hp) n) p)
    (by simpa only [mul_assoc] using (hasSum_countMoment d p).mul_right _)
  refine ⟨memLp_of_pow hp hV I, le_of_pow_le_pow_left₀ hp (by positivity) ?_⟩
  rw [lpNorm_pow hp hV.aestronglyMeasurable, mul_pow, div_pow, div_mul_eq_mul_div]
  refine E.trans ?_
  gcongr
  exact (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (by linarith) hp)

/-- The normalized Poisson sum of a centred variable at the even order p = k + 2. The constant c
can be any number with d ≤ (c d)^p. The smallest is d^(1/p-1), and 1/√d is allowed if d ≥ 1. -/
theorem sum_lp_centered (ind : iIndepFun X μ) {k : ℕ} (hk : Even k) {c : ℝ} (c0 : 0 ≤ c)
    (hc : (d:ℝ) ≤ (c*d)^(k+2)) (hY : MemLp Y (k+2 : ℕ) μ) (hz : (∫ w, Y w ∂μ) = 0) :
    lpNorm V (k+2 : ℕ) μ ≤
      c * lpNorm Y (k+2 : ℕ) μ + 2 * (countMoment d (k+3) + 1) / d * lpNorm Y k μ := by
  have hp : k+2 ≠ 0 := by omega
  have ek : Even (k+2) := hk.add even_two
  have M0 := countMoment_nonneg d (k+3)
  set M := countMoment d (k+3) with eM
  set a := lpNorm Y (k+2 : ℕ) μ with ea
  set K := lpNorm Y k μ
  have a0 : 0 ≤ a := lpNorm_nonneg
  have K0 : 0 ≤ K := lpNorm_nonneg
  have ev : (∫ w, Y w ^ (k+2) ∂μ) = a ^ (k+2) := by
    rw [ea, lpNorm_pow hp hY.aestronglyMeasurable]; simp_rw [ek.pow_abs]
  have E := (mixture_pow_le mix hV hX (p := k+2)
    (B := fun n => n * a^(k+2) + 2^(k+2) * (n:ℝ)^(k+3) * K^(k+2))
    (S := d * a^(k+2) + M * (2^(k+2) * K^(k+2)))
    (fun n => by simpa using (memLp_sum copies hY n).integrable_norm_pow hp)
    (fun n => by
      simp_rw [ek.pow_abs, ← ev]
      exact fixed_even hX ind copies hY hz n)
    ((((hasSum_count d).mul_right (a^(k+2))).add ((hasSum_countMoment d (k+3)).mul_right
      (2^(k+2) * K^(k+2)))).congr_fun fun n => by ring)).2
  refine le_of_pow_le_pow_left₀ hp (by positivity) ?_
  rw [lpNorm_pow hp hV.aestronglyMeasurable]
  refine (E.trans ?_).trans (pow_add_pow_le (by positivity) (by positivity) hp)
  have dp := pow_pos hd (k+2)
  rw [mul_pow] at hc
  rw [add_div]
  gcongr ?_ + ?_
  · rw [mul_pow, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ dp).mpr hc) (by positivity)
  · rw [mul_pow, div_pow, mul_pow, div_mul_eq_mul_div]
    have : M ≤ (M+1)^(k+2) := (by linarith : M ≤ M+1).trans (le_self_pow₀ (by linarith) hp)
    calc M * (2^(k+2)*K^(k+2)) / (d:ℝ)^(k+2) = 2^(k+2)*M*K^(k+2)/(d:ℝ)^(k+2) := by ring
      _ ≤ _ := by gcongr

end
end SparseLaw.AmplitudeEdge
