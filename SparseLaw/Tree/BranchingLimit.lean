module

public import SparseLaw.Tree.MomentNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! The limit W of the normalized generations of the Poisson tree, and its moments.

Let G n = d⁻ⁿ · (size of generation n), so G 0 = 1 and G (n+1) = S G n with the normalized child sum
S. The increment G (n+1) - G n = S (G n - G (n-1)) is centred, so in a moment norm it decreases
geometrically (`gap_G`). Hence the generations converge almost surely and in every L^p. Their limit
W = `amplitude d` satisfies W = S W and E W = 1 (`amplitude_limit`, `Limit.fixed`).

* W has moments of every order (`amplitude_mem`), and E W² = d/(d-1) (`amplitude_second_moment`).
* S'W is independent of W = S W (`mean_side_mul`), so E[S'W · W²] = 1/(1-1/d) (`cubic_constant`).

`cubic_moment` transfers the last constant to all inputs and messages that are close to a multiple
of W. It is the source of the cubic coefficient in the edge law and in the dynamics. -/
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped NNReal
noncomputable section
namespace SparseLaw.Stationary.Tree
open PoissonMoments AmplitudeEdge

/-! ### Normalized generations -/

/-- The size of generation n divided by dⁿ. -/
abbrev normalizedGeneration (d : ℝ≥0) := offspring.gen (d : ℝ)

local notation "G" => normalizedGeneration

variable {d : ℝ≥0}

/-- Each generation is the child sum of the previous one. -/
lemma nextG (d : ℝ≥0) (n : ℕ) :
    G d (n+1) = branchInput offspring d 0 true (G d n) := by
  funext w
  simp [normalizedGeneration, LogRatio.Tree.gen, branchInput]

lemma measurable_G (d : ℝ≥0) (n : ℕ) : Measurable (G d n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => rw [nextG]; exact measurable_branchInput _ _ ih _

private lemma nonneg_G (d : ℝ≥0) (n : ℕ) (w : Env) : 0 ≤ G d n w := by
  induction n generalizing w with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [nextG, branchInput, LogRatio.Tree.avg]
    have := Finset.sum_nonneg (s := Finset.univ) fun i _ => ih (offspring.child w true i)
    positivity

private lemma mem_G (hd : 0 < (d:ℝ)) (p n : ℕ) : MemLp (G d n) p (poisson d) := by
  induction n with
  | zero => exact memLp_const (1:ℝ)
  | succ n ih => rw [nextG]; exact memLp_side hd (measurable_G d n) ih

private lemma integrable_G (hd : 0 < (d:ℝ)) (n : ℕ) : Integrable (G d n) (poisson d) :=
  memLp_one_iff_integrable.mp (by simpa using mem_G hd 1 n)

private lemma mean_G (hd : 0 < (d:ℝ)) (n : ℕ) : (∫ w, G d n w ∂poisson d) = 1 := by
  induction n with
  | zero => simp [normalizedGeneration, LogRatio.Tree.gen]
  | succ n ih => rw [nextG, ← ih]; exact integral_side hd (measurable_G d n) (integrable_G hd n)

private lemma mem_sub_G (hd : 0 < (d:ℝ)) (p n m : ℕ) :
    MemLp (fun w => G d n w - G d m w) p (poisson d) := (mem_G hd p n).sub (mem_G hd p m)

/-- In a moment norm the increments decrease geometrically, so the generations are Cauchy. -/
private lemma gap_G (hd : 1 < (d:ℝ)) (n : ℕ) : ∃ κ r a : ℝ, 0 < κ ∧ 0 < r ∧ r < 1 ∧ 0 ≤ a ∧
    ∀ N k, momentNorm d κ n (fun w => G d (N+k) w - G d N w) ≤ a * r^N := by
  have dp : 0 < (d:ℝ) := by linarith
  obtain ⟨r, r0, r1, hr⟩ := exists_rate hd
  obtain ⟨κ, κ0, H⟩ := exists_momentNorm hd hr n
  let a := momentNorm d κ n fun w => G d (0+1) w - G d 0 w
  have a0 : 0 ≤ a := momentNorm_nonneg κ0
  have s0 : 0 < 1 - r := by linarith
  have step (k : ℕ) : momentNorm d κ n (fun w => G d (k+1) w - G d k w) ≤ r^k * a := by
    refine le_geom (u := fun k => momentNorm d κ n fun w => G d (k+1) w - G d k w) r0.le k fun j _ => ?_
    have e : (fun w => G d (j+1+1) w - G d (j+1) w) =
        side d true (fun w => G d (j+1) w - G d j w) := by
      funext w
      rw [side_sub, nextG d (j+1), nextG d j]; rfl
    rw [e]
    refine H true ((measurable_G d _).sub (measurable_G d _)) (mem_sub_G dp _ _ _) ?_
    rw [integral_sub (integrable_G dp _) (integrable_G dp _), mean_G dp, mean_G dp, sub_self]
  refine ⟨κ, r, a/(1-r), κ0, r0, r1, by positivity, fun N k => ?_⟩
  have sum : momentNorm d κ n (fun w => G d (N+k) w - G d N w) ≤ a/(1-r) * (r^N - r^(N+k)) := by
    induction k with
    | zero => simp [AmplitudeEdge.momentNorm]
    | succ k ih =>
      have t := momentNorm_add (n := n) (z := fun w => G d (N+k) w - G d N w) κ0
        (mem_sub_G dp _ (N+k+1) (N+k))
      simp only [sub_add_sub_cancel] at t
      refine (t.trans (add_le_add (step _) ih)).trans_eq ?_
      rw [← add_assoc, pow_succ]; field_simp; ring
  exact sum.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))

/-- The generations are Cauchy in every L^p, at a summable rate. -/
private lemma cauchy_G (hd : 1 < (d:ℝ)) {p : ℕ} (hp : 1 ≤ p) : ∃ B : ℕ → ENNReal, ∑' i, B i ≠ ⊤ ∧
    ∀ N n m : ℕ, N ≤ n → N ≤ m → eLpNorm (G d n - G d m) p (poisson d) < B N := by
  have dp : 0 < (d:ℝ) := by linarith
  obtain ⟨κ, r, a, κ0, r0, r1, a0, H⟩ := gap_G hd p
  let K := (κ^p)⁻¹ * a
  have K0 : 0 ≤ K := by positivity
  refine ⟨fun N => ENNReal.ofReal ((2*K+1) * r^N), ?_, fun N n m hn hm => ?_⟩
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((summable_geometric_of_lt_one r0.le r1).mul_left _)]
    exact ENNReal.ofReal_ne_top
  have close (n : ℕ) (h : N ≤ n) : lpNorm (fun w => G d n w - G d N w) p (poisson d) ≤ K * r^N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    refine (lpNorm_le_momentNorm κ0 (n := p) (by omega) (mem_sub_G dp _ _ _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (H N k) (by positivity)
  have t := lpNorm_sub_le (g := fun w => G d m w - G d N w) (mem_sub_G dp p n N)
    (by exact_mod_cast hp)
  rw [show ((fun w => G d n w - G d N w) - fun w => G d m w - G d N w) = G d n - G d m by
    ext w; simp] at t
  refine (ENNReal.lt_ofReal_iff_toReal_lt (mem_sub_G dp p n m).eLpNorm_ne_top).mpr ?_
  refine (t.trans (add_le_add (close n hn) (close m hm))).trans_lt ?_
  linarith [pow_pos r0 N]

/-! ### The limit -/

/-- W is the almost sure and L² limit of the normalized generations. -/
structure Limit (d : ℝ≥0) (W : Env → ℝ) : Prop where
  meas : Measurable W
  square : MemLp W 2 (poisson d)
  unit : (∫ w, W w ∂poisson d) = 1
  path : ∀ᵐ w ∂poisson d, Tendsto (fun n => G d n w) atTop (𝓝 (W w))
  quadratic : Tendsto (fun n => eLpNorm (G d n - W) 2 (poisson d)) atTop (𝓝 0)

/-- An almost sure limit of the generations is a limit in every L^p. -/
private lemma lp_limit (hd : 1 < (d:ℝ)) {W : Env → ℝ}
    (path : ∀ᵐ w ∂poisson d, Tendsto (fun n => G d n w) atTop (𝓝 (W w))) {p : ℕ} (hp : 1 ≤ p) :
    MemLp W p (poisson d) ∧ Tendsto (fun n => eLpNorm (G d n - W) p (poisson d)) atTop (𝓝 0) := by
  obtain ⟨B, sum, gap⟩ := cauchy_G hd hp
  have mem := mem_G (d := d) (by linarith) p
  have t := Lp.cauchy_tendsto_of_tendsto (fun n => (mem n).aestronglyMeasurable) W sum gap path
  exact ⟨Lp.memLp_of_cauchy_tendsto (by exact_mod_cast hp) mem W t, t⟩

/-- The normalized generations converge for d > 1. -/
theorem exists_limit (hd : 1 < (d : ℝ)) : ∃ W, Limit d W := by
  have dp : 0 < (d:ℝ) := by linarith
  obtain ⟨B, sum, gap⟩ := cauchy_G hd le_rfl
  have a := fun n => (measurable_G d n).aestronglyMeasurable (μ := poisson d)
  obtain ⟨W, mW, path⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae a
    (Lp.ae_tendsto_of_cauchy_eLpNorm a (by simp) sum gap)
  obtain ⟨m2, t2⟩ := lp_limit hd path one_le_two
  have t1 := (lp_limit hd path le_rfl).2
  have i := tendsto_integral_of_L1' W (.of_forall fun n => integrable_G dp n) (by simpa using t1)
  simp_rw [mean_G dp] at i
  exact ⟨W, mW.measurable, m2, tendsto_nhds_unique i tendsto_const_nhds, path, t2⟩

/-- W is a fixed point of the child sum. -/
lemma Limit.fixed {W : Env → ℝ} (L : Limit d W) :
    W =ᵐ[poisson d] branchInput offspring d 0 true W := by
  filter_upwards [L.path, children_ae L.path] with w hw ch
  simp only [branchInput, zero_add]
  exact tendsto_nhds_unique (hw.comp (tendsto_add_atTop_nat 1))
    ((tendsto_finsetSum _ fun i _ => ch true i).div_const (d:ℝ))

/-- The version of the generation limit that is used throughout. -/
def amplitude (d : ℝ≥0) : Env → ℝ := Classical.epsilon (Limit d)

/-- `amplitude` is a limit of the generations. -/
theorem amplitude_limit (hd : 1 < (d:ℝ)) : Limit d (amplitude d) :=
  Classical.epsilon_spec (exists_limit hd)

/-! ### Moments of W -/

/-- W has moments of every order. -/
theorem amplitude_mem (hd : 1 < (d:ℝ)) (p : ℕ) : MemLp (amplitude d) p (poisson d) :=
  (lp_limit hd (amplitude_limit hd).path (Nat.le_add_left 1 p)).1.mono_exponent
    (by exact_mod_cast p.le_succ)

lemma amplitude_nonneg (hd : 1 < (d:ℝ)) : ∀ᵐ w ∂poisson d, 0 ≤ amplitude d w :=
  (amplitude_limit hd).path.mono fun w h => ge_of_tendsto h (.of_forall fun n => nonneg_G d n w)

/-- E W² = d/(d-1), so Var W = 1/(d-1). The second moment b of W = S W satisfies b = 1 + b/d. -/
theorem amplitude_second_moment (hd : 1 < (d:ℝ)) :
    (∫ w, amplitude d w ^ 2 ∂poisson d) = (d:ℝ) / (d - 1) := by
  have dp : 0 < (d:ℝ) := by linarith
  have L := amplitude_limit hd
  have m (j : ℕ) : Integrable (fun w => amplitude d w ^ j) (poisson d) :=
    integrable_pow_of_memLp (amplitude_mem hd j) le_rfl
  have R : Raw (poisson d) (amplitude d) 1 _ _ :=
    ⟨⟨by simpa using m 1, L.unit⟩, ⟨m 2, rfl⟩, ⟨m 3, rfl⟩⟩
  have S := (root_step d 0 L.meas).2
  have two := (S.mix.raw S.measurable S.iid S.children (amplitude_nonneg hd) le_rfl dp
    S.copies.aemeasurable_snd (side_nonneg (b := true) (amplitude_nonneg hd)) R).two.eq
  rw [← integral_congr_ae (L.fixed.mono fun w h => congrArg (· ^ 2) h)] at two
  have : (d:ℝ) - 1 ≠ 0 := by linarith
  field_simp at two ⊢
  linarith

/-- W as a constant family in the calculus of `Tame`. -/
lemma amplitude_tame {ι : Type*} {l : Filter ι} (hd : 1 < (d:ℝ)) :
    Tame d l (fun _ => amplitude d) (fun _ => 1) :=
  ⟨fun _ => (amplitude_limit hd).meas, fun p => .of_forall fun _ => amplitude_mem hd p,
    fun _ => isBigO_const_const _ one_ne_zero _⟩

/-- S'W has mean one and is independent of W = S W. -/
lemma mean_side_mul (hd : 1 < (d:ℝ)) {f : ℝ → ℝ} (hf : Measurable f) {a : ℝ}
    (m : Mean (poisson d) (fun w => f (amplitude d w)) a) :
    Mean (poisson d) (fun w => side d false (amplitude d) w * f (amplitude d w)) a := by
  have dp : 0 < (d:ℝ) := by linarith
  have L := amplitude_limit hd
  have W1 := L.square.integrable one_le_two
  have one : Mean (poisson d) (side d false (amplitude d)) 1 :=
    ⟨integrable_side dp L.meas W1, (integral_side dp L.meas W1).trans L.unit⟩
  have ind : IndepFun (side d false (amplitude d)) (fun w => f (amplitude d w)) (poisson d) :=
    (((vside_side L.meas).indep L.meas).symm.comp measurable_id hf).congr .rfl
      (L.fixed.mono fun w h => congrArg f h.symm)
  simpa using one.mul m ind

/-- E[S'W · W²] = E W² = 1/(1-1/d). -/
lemma cubic_constant (hd : 1 < (d:ℝ)) : Mean (poisson d)
    (fun w => side d false (amplitude d) w * (amplitude d w * amplitude d w)) (1/(1-1/(d:ℝ))) := by
  refine mean_side_mul hd (f := fun x => x*x) (by fun_prop) ?_
  simp only [← pow_two]
  refine ⟨integrable_pow_of_memLp (amplitude_mem hd 2) le_rfl, (amplitude_second_moment hd).trans ?_⟩
  have : (d:ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- The computation behind the cubic balance. If the inputs U and V and the message Y are a S'W, a W and
a W up to O(ω) in every L^p, then E[U V Y] = a³/(1-1/d) + O(ω). -/
theorem cubic_moment {ι : Type*} {l : Filter ι} {ω a : ι → ℝ} {U V Y : ι → Env → ℝ}
    (hd : 1 < (d:ℝ)) (ha : a =O[l] (fun _ => (1:ℝ)))
    (hV : Tame d l V (fun _ => 1)) (hY : Tame d l Y (fun _ => 1))
    (dU : Tame d l (fun i w => U i w - a i * side d false (amplitude d) w) ω)
    (dV : Tame d l (fun i w => V i w - a i * amplitude d w) ω)
    (dY : Tame d l (fun i w => Y i w - a i * amplitude d w) ω)
    (int : ∀ᶠ i in l, Integrable (fun w => U i w * (V i w * Y i w)) (poisson d)) :
    (fun i => (∫ w, U i w * (V i w * Y i w) ∂poisson d) - 1/(1-1/(d:ℝ)) * a i ^ 3) =O[l] ω := by
  have A : Tame d l (fun i _ => a i) (fun _ => 1) := .const ha
  have W := amplitude_tame (l := l) hd
  have P := dU.mul_sub_mul (dV.mul_sub_mul dY hY (A.mul_one W)) (hV.mul_one hY)
    (A.mul_one (W.side (by linarith) false))
  refine P.integral.congr' ?_ .rfl
  have c := cubic_constant hd
  filter_upwards [int] with i h
  have e (w : Env) : U i w * (V i w * Y i w) - a i * side d false (amplitude d) w *
      (a i * amplitude d w * (a i * amplitude d w)) = U i w * (V i w * Y i w) -
      a i ^ 3 * (side d false (amplitude d) w * (amplitude d w * amplitude d w)) := by ring
  simp only [e]
  rw [integral_sub h (c.int.const_mul _), integral_const_mul, c.eq, mul_comm]

end SparseLaw.Stationary.Tree
