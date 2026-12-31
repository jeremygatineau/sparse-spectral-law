module

public import SparseLaw.Tree.Moments
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! The weighted moment norm, in which the child sum contracts.

Let S y = d⁻¹ Σ y(child) be the normalized child sum on the Poisson tree, with d > 1. On centred
functions S multiplies the L² norm by d^(-1/2) < 1. In higher L^p this holds only up to a multiple of
the next lower norm (`side_sharp`):

  ‖S y‖_{2j+2} ≤ d^(-1/2) ‖y‖_{2j+2} + C_j ‖y‖_{2j}.

So we add the norms with rapidly decreasing weights, N(y) = ‖y‖₂ + κ ‖y‖₄ + ... + κⁿ ‖y‖_{2n+2}. In
N(S y) each remainder is κ C_j times the previous term of the sum. Hence for every ρ > d^(-1/2) a
small κ gives N(S y) ≤ ρ N(y) for all centred y. This is the main theorem `exists_momentNorm`. Since
N is equivalent to the norm of L^{2n+2}, one contraction replaces an induction over the moments.
`momentNorm_step` is the resulting one-step bound for all moments of a message. -/
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Finset
open scoped NNReal
noncomputable section
namespace SparseLaw.AmplitudeEdge
open Stationary Stationary.Tree

/-- The weighted moment norm N(y) = Σ_{j ≤ n} κ^j ‖y‖_{2j+2} on functions on the Poisson tree. -/
def momentNorm (d : ℝ≥0) (κ : ℝ) (n : ℕ) (y : Env → ℝ) : ℝ :=
  ∑ j ∈ range (n+1), κ^j * lpNorm y (2*j+2 : ℕ) (poisson d)

variable {d : ℝ≥0} {κ : ℝ} {n : ℕ} {y z : Env → ℝ}

/-! ### It is a norm on L^{2n+2} -/

private lemma memLp_term (hy : MemLp y (2*n+2 : ℕ) (poisson d)) {j : ℕ} (hj : j ∈ range (n+1)) :
    MemLp y (2*j+2 : ℕ) (poisson d) :=
  hy.mono_exponent (by have := mem_range.mp hj; exact_mod_cast (by omega : 2*j+2 ≤ 2*n+2))

lemma momentNorm_nonneg (κ0 : 0 < κ) : 0 ≤ momentNorm d κ n y :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) lpNorm_nonneg

lemma momentNorm_congr (h : y =ᵐ[poisson d] z) : momentNorm d κ n y = momentNorm d κ n z :=
  sum_congr rfl fun _ _ => congrArg _ (congrArg ENNReal.toReal (eLpNorm_congr_ae h))

/-- The moment norm is monotone. -/
lemma momentNorm_mono (κ0 : 0 < κ) (my : Measurable y) (hz : MemLp z (2*n+2 : ℕ) (poisson d))
    (h : ∀ᵐ v ∂poisson d, |y v| ≤ |z v|) : momentNorm d κ n y ≤ momentNorm d κ n z :=
  sum_le_sum fun _ hj =>
    mul_le_mul_of_nonneg_left (lpNorm_mono_ae' (memLp_term hz hj) my h).2 (by positivity)

/-- The triangle inequality. -/
lemma momentNorm_add (κ0 : 0 < κ) (hy : MemLp y (2*n+2 : ℕ) (poisson d)) :
    momentNorm d κ n (fun v => y v + z v) ≤ momentNorm d κ n y + momentNorm d κ n z := by
  unfold momentNorm
  rw [← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (lpNorm_add_le (memLp_term hy hj)
    (by exact_mod_cast (by omega : 1 ≤ 2*j+2))) (by positivity)

lemma momentNorm_smul (c : ℝ) : momentNorm d κ n (fun v => c * y v) = |c| * momentNorm d κ n y := by
  unfold momentNorm
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have := lpNorm_const_smul (p := (2*j+2 : ℕ)) (μ := poisson d) c y
  change κ^j * lpNorm (c • y) _ _ = _
  rw [this, coe_nnNorm, Real.norm_eq_abs]; ring

/-- Each term is at most the sum. -/
lemma term_le_momentNorm (κ0 : 0 < κ) {j : ℕ} (hj : j ≤ n) :
    κ^j * lpNorm y (2*j+2 : ℕ) (poisson d) ≤ momentNorm d κ n y :=
  single_le_sum (f := fun j => κ^j * lpNorm y (2*j+2 : ℕ) (poisson d))
    (fun _ _ => mul_nonneg (by positivity) lpNorm_nonneg) (mem_range.mpr (by omega))

/-- The moment norm controls the L² norm with constant one. -/
lemma two_le_momentNorm (κ0 : 0 < κ) : lpNorm y (2:ℕ) (poisson d) ≤ momentNorm d κ n y := by
  simpa using term_le_momentNorm (y := y) (d := d) κ0 n.zero_le

/-- The moment norm controls every norm up to order 2n+2. -/
lemma lpNorm_le_momentNorm (κ0 : 0 < κ) {p : ℕ} (hp : p ≤ 2*n+2) (hy : MemLp y (2*n+2 : ℕ) (poisson d)) :
    lpNorm y p (poisson d) ≤ (κ^n)⁻¹ * momentNorm d κ n y := by
  rw [← div_eq_inv_mul, le_div_iff₀' (by positivity)]
  exact (mul_le_mul_of_nonneg_left (lpNorm_mono_nat hp hy) (by positivity)).trans
    (term_le_momentNorm κ0 le_rfl)

/-! ### The contraction -/

/-- For every order and every ρ > d^(-1/2) there is a moment norm in which both child sums multiply
centred functions by at most ρ. -/
theorem exists_momentNorm (hd : 1 < (d:ℝ)) {ρ : ℝ} (hρ : 1/√(d:ℝ) < ρ) (n : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (b : Bool) {y : Env → ℝ}, Measurable y →
      MemLp y (2*n+2 : ℕ) (poisson d) → (∫ v, y v ∂poisson d) = 0 →
      momentNorm d κ n (side d b y) ≤ ρ * momentNorm d κ n y := by
  have s1 : 1 ≤ √(d:ℝ) := Real.one_le_sqrt.mpr hd.le
  have hc (j : ℕ) : (d:ℝ) ≤ (1/√(d:ℝ)*d)^(2*j+2) := by
    rw [one_div_mul_eq_div, Real.div_sqrt]
    calc (d:ℝ) = √(d:ℝ)^2 := (Real.sq_sqrt d.coe_nonneg).symm
      _ ≤ _ := pow_le_pow_right₀ s1 (by omega)
  choose C C0 hC using fun j : ℕ =>
    side_sharp (d := d) (by linarith) (even_two_mul j) (by positivity) (hc j)
  let A := ∑ j ∈ range (n+1), C j
  have A0 : 0 ≤ A := sum_nonneg fun j _ => C0 j
  let κ := (ρ - 1/√(d:ℝ))/(A+1)
  have κ0 : 0 < κ := div_pos (sub_pos.mpr hρ) (by positivity)
  have κA : A * κ ≤ ρ - 1/√(d:ℝ) := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨κ, κ0, fun b y my hy hz => ?_⟩
  have N0 := momentNorm_nonneg (d := d) (n := n) (y := y) κ0
  -- the lower norm in the term of order 2j+2 belongs to the previous term
  have lower (j : ℕ) (hj : j ∈ range (n+1)) :
      κ^j * lpNorm y (2*j : ℕ) (poisson d) ≤ κ * momentNorm d κ n y := by
    cases j with
    | zero => simpa using mul_nonneg κ0.le N0
    | succ j =>
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (term_le_momentNorm κ0 (by have := mem_range.mp hj; omega)) κ0.le
  calc momentNorm d κ n (side d b y)
      ≤ ∑ j ∈ range (n+1), (1/√(d:ℝ) * (κ^j * lpNorm y (2*j+2 : ℕ) (poisson d)) +
          C j * (κ * momentNorm d κ n y)) := by
        refine sum_le_sum fun j hj => ?_
        have h1 := mul_le_mul_of_nonneg_left (hC j b my (memLp_term hy hj) hz) (pow_pos κ0 j).le
        have h2 := mul_le_mul_of_nonneg_left (lower j hj) (C0 j)
        linarith
    _ = (1/√(d:ℝ) + A * κ) * momentNorm d κ n y := by
        rw [sum_add_distrib, ← mul_sum, ← sum_mul]; simp only [momentNorm, A]; ring
    _ ≤ ρ * momentNorm d κ n y := mul_le_mul_of_nonneg_right (by linarith) N0

/-- A rate between d^(-1/2) and 1. -/
lemma exists_rate (hd : 1 < (d:ℝ)) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 1/√(d:ℝ) < r := by
  have s1 : 1 < √(d:ℝ) := Real.lt_sqrt_of_sq_lt (by simpa using hd)
  obtain ⟨r, a, b⟩ := exists_between ((div_lt_one (by linarith)).mpr s1 : 1/√(d:ℝ) < 1)
  exact ⟨r, (by positivity : 0 ≤ 1/√(d:ℝ)).trans_lt a, b, a⟩

/-- One step of a message. If 0 ≤ q y' ≤ a + S y with y ≥ 0, then q N(y') ≤ ρ N(y) + C (a + E y).
Messages satisfy the assumption whether they are stationary (y' = y) or not, so this bounds all their
moments by the first one. The proof applies the contraction to y - E y. -/
theorem momentNorm_joint (hd : 1 < (d:ℝ)) {ρ : ℝ} (hρ : 1/√(d:ℝ) < ρ) (n : ℕ) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧
    (∀ (b : Bool) {y : Env → ℝ}, Measurable y → MemLp y (2*n+2 : ℕ) (poisson d) →
      (∫ v, y v ∂poisson d) = 0 → momentNorm d κ n (side d b y) ≤ ρ * momentNorm d κ n y) ∧
    ∀ {y y' : Env → ℝ} {a q : ℝ}, Measurable y → Measurable y' →
      MemLp y (2*n+2 : ℕ) (poisson d) → 0 ≤ q → 0 ≤ a → (∀ᵐ v ∂poisson d, 0 ≤ y v) →
      (∀ᵐ v ∂poisson d, 0 ≤ y' v ∧ q * y' v ≤ a + side d true y v) →
      q * momentNorm d κ n y' ≤ ρ * momentNorm d κ n y + C * (a + ∫ v, y v ∂poisson d) := by
  have dp : 0 < (d:ℝ) := by linarith
  have ρ0 : 0 < ρ := (by positivity : 0 ≤ 1/√(d:ℝ)).trans_lt hρ
  obtain ⟨κ, κ0, H⟩ := exists_momentNorm hd hρ n
  let one : Env → ℝ := fun _ => 1
  let N := momentNorm d κ n one
  let M := momentNorm d κ n (side d true one)
  have N0 : 0 ≤ N := momentNorm_nonneg κ0
  have M0 : 0 ≤ M := momentNorm_nonneg κ0
  refine ⟨κ, (ρ+1)*N + M, κ0, by positivity, H, fun {y y' a q} my my' hy q0 a0 yn h => ?_⟩
  set b := ∫ v, y v ∂poisson d
  have b0 : 0 ≤ b := integral_nonneg_of_ae yn
  let c := fun v => y v - b
  have mc : Measurable c := my.sub measurable_const
  have hc : MemLp c (2*n+2 : ℕ) (poisson d) := hy.sub (memLp_const b)
  have zc : (∫ v, c v ∂poisson d) = 0 := by
    rw [integral_sub (hy.integrable (by exact_mod_cast (by omega : 1 ≤ 2*n+2)))
      (integrable_const _)]
    simp [b]
  have Sc := memLp_side (b := true) dp mc hc
  have S1 := memLp_side (b := true) (y := one) (p := 2*n+2) dp measurable_const (memLp_const 1)
  have ha : MemLp (fun v => a * one v) (2*n+2 : ℕ) (poisson d) := memLp_const (a*1)
  have upper : q * momentNorm d κ n y' ≤ momentNorm d κ n
      (fun v => side d true c v + (a * one v + b * side d true one v)) := by
    rw [← abs_of_nonneg q0, ← momentNorm_smul]
    refine momentNorm_mono κ0 (my'.const_mul _) (Sc.add (ha.add (S1.const_mul b))) ?_
    filter_upwards [h] with v ⟨h0, e⟩
    rw [abs_of_nonneg (by positivity)]
    refine e.trans (le_trans (le_of_eq ?_) (le_abs_self _))
    rw [side_sub, ← side_mul]; simp only [one, mul_one]; ring
  have centre : momentNorm d κ n c ≤ momentNorm d κ n y + b * N := by
    have := momentNorm_add (κ := κ) (z := fun v => (-b) * one v) κ0 hy
    rw [momentNorm_smul, abs_neg, abs_of_nonneg b0] at this
    simpa only [one, mul_one, ← sub_eq_add_neg] using this
  have t1 := momentNorm_add (z := fun v => a * one v + b * side d true one v) κ0 Sc
  have t2 := momentNorm_add (z := fun v => b * side d true one v) κ0 ha
  rw [momentNorm_smul, momentNorm_smul, abs_of_nonneg a0, abs_of_nonneg b0] at t2
  have t3 := (H true mc hc zc).trans (mul_le_mul_of_nonneg_left centre ρ0.le)
  have g1 := mul_nonneg a0 (by positivity : 0 ≤ ρ*N + M)
  have g2 := mul_nonneg b0 N0
  simp only [N, M] at *
  linarith

/-- One step of a message. If 0 ≤ q y' ≤ a + S y with y ≥ 0, then q N(y') ≤ ρ N(y) + C (a + E y).
Messages satisfy the assumption whether they are stationary (y' = y) or not, so this bounds all their
moments by the first one. The proof applies the contraction to y - E y. -/
theorem momentNorm_step (hd : 1 < (d:ℝ)) {ρ : ℝ} (hρ : 1/√(d:ℝ) < ρ) (n : ℕ) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∀ {y y' : Env → ℝ} {a q : ℝ}, Measurable y → Measurable y' →
      MemLp y (2*n+2 : ℕ) (poisson d) → 0 ≤ q → 0 ≤ a → (∀ᵐ v ∂poisson d, 0 ≤ y v) →
      (∀ᵐ v ∂poisson d, 0 ≤ y' v ∧ q * y' v ≤ a + side d true y v) →
      q * momentNorm d κ n y' ≤ ρ * momentNorm d κ n y + C * (a + ∫ v, y v ∂poisson d) := by
  obtain ⟨κ, C, κ0, C0, _, G⟩ := momentNorm_joint hd hρ n
  exact ⟨κ, C, κ0, C0, G⟩

/-- The solution of the affine recursion v(k+1) ≤ θ v(k) + B with θ < 1. -/
lemma geometric {v : ℕ → ℝ} {θ B : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ < 1) (B0 : 0 ≤ B) {k : ℕ}
    (h : ∀ j < k, v (j+1) ≤ θ * v j + B) : v k ≤ θ^k * v 0 + B/(1-θ) := by
  have c := div_mul_cancel₀ B (sub_pos.mpr θ1).ne'
  have g := le_geom (u := fun j => v j - B/(1-θ)) θ0 k fun j hj => by linarith [h j hj]
  have := mul_nonneg (pow_nonneg θ0 k) (div_nonneg B0 (sub_pos.mpr θ1).le)
  linarith

/-! ### Families

A family is O(ω) in every L^p iff all its moment norms are. So the calculus of `Tame` and the
contraction in a moment norm can be combined freely. -/

variable {ι : Type*} {l : Filter ι} {u Z R : ι → Env → ℝ} {ω : ι → ℝ}

/-- Every moment norm of a tame family has its order. -/
lemma Tame.momentNorm (h : Tame d l u ω) (κ : ℝ) (n : ℕ) :
    (fun i => AmplitudeEdge.momentNorm d κ n (u i)) =O[l] ω :=
  IsBigO.fun_sum fun _ _ => (h.bd _).const_mul_left _

/-- A family is tame if for every order one of its moment norms is at most O(ω). -/
lemma Tame.of_momentNorm (mu : ∀ i, Measurable (u i))
    (mem : ∀ p : ℕ, ∀ᶠ i in l, MemLp (u i) p (poisson d))
    (h : ∀ n, ∃ κ : ℝ, 0 < κ ∧ ∃ B : ι → ℝ, B =O[l] ω ∧
      ∀ᶠ i in l, AmplitudeEdge.momentNorm d κ n (u i) ≤ B i) : Tame d l u ω := by
  refine ⟨mu, mem, fun p => ?_⟩
  obtain ⟨κ, κ0, B, hB, H⟩ := h p
  refine (IsBigO.of_bound (κ^p)⁻¹ ?_).trans hB
  filter_upwards [mem (2*p+2), H] with i hi H
  rw [Real.norm_of_nonneg lpNorm_nonneg]
  exact (lpNorm_le_momentNorm κ0 (by omega) hi).trans
    (mul_le_mul_of_nonneg_left (H.trans (Real.le_norm_self _)) (by positivity))

/-- A centred solution of Z = S Z + R is of the order of R. -/
theorem Tame.absorb (hd : 1 < (d:ℝ)) (mZ : ∀ i, Measurable (Z i))
    (hZ : ∀ p : ℕ, ∀ᶠ i in l, MemLp (Z i) p (poisson d)) (hR : Tame d l R ω)
    (centred : ∀ᶠ i in l, (∫ v, Z i v ∂poisson d) = 0)
    (e : ∀ᶠ i in l, Z i =ᵐ[poisson d] fun v => AmplitudeEdge.side d true (Z i) v + R i v) :
    Tame d l Z ω := by
  obtain ⟨r, r0, r1, hr⟩ := exists_rate hd
  refine .of_momentNorm mZ hZ fun n => ?_
  obtain ⟨κ, κ0, H⟩ := exists_momentNorm hd hr n
  refine ⟨κ, κ0, _, (hR.momentNorm κ n).const_mul_left (1/(1-r)), ?_⟩
  filter_upwards [hZ (2*n+2), centred, e] with i m c e
  have s := H true (mZ i) m c
  have a := momentNorm_add (z := R i) κ0 (memLp_side (b := true) (by linarith) (mZ i) m)
  rw [← momentNorm_congr e] at a
  rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
  linarith

end SparseLaw.AmplitudeEdge
