module

public import SparseLaw.Tree.Contraction
public import SparseLaw.Tree.SumMoments
public import SparseLaw.Tree.TwoType
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! The normalized child sum on the Poisson tree, and a big-O calculus in every L^p at once.

`side d true y` and `side d false y` are d⁻¹ Σ y(child) over the V-children and the U-children of
the root. Written S y and S' y, they have the same law, preserve means (`integral_side`), are
bounded on every L^p (`side_lp`) and divide the second moment of a centred y by d (`side_second`).
`side_sharp` is the estimate of `Tree/SumMoments` for higher even moments. Functions of the V-side
(`VSide`) are independent of S' y, so their products lose no moment.

`Tame d l u ω` says that a family u = O(ω) along the filter l in every L^p. The neighbourhood on
which the bound holds may depend on p, exactly as the thresholds of a contraction argument do. Tame
families form an algebra on which both child sums act. -/
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped NNReal
noncomputable section
namespace SparseLaw.AmplitudeEdge
open PoissonMoments Stationary Stationary.Tree

/-! ### The normalized child sum -/

/-- Normalized child sum over the V-branches (true) or the U-branches (false). -/
def side (d : ℝ≥0) (b : Bool) (y : Env → ℝ) : Env → ℝ := branchInput offspring d 0 b y

variable {d : ℝ≥0} {b : Bool} {y z : Env → ℝ}

lemma measurable_side (my : Measurable y) : Measurable (side d b y) := measurable_branchInput d 0 my b

/-- The input at the root is the shifted child sum. -/
lemma branchInput_side (η : ℝ) (y : Env → ℝ) (w : Env) :
    branchInput offspring d η b y w = η + side d b y w := by simp [side, branchInput]

/-- The child sum is linear. -/
lemma side_mul (c : ℝ) (y : Env → ℝ) (w : Env) :
    side d b (fun v => c * y v) w = c * side d b y w := by
  simp only [side, branchInput, LogRatio.Tree.avg, ← Finset.mul_sum]; ring

lemma side_sub (y z : Env → ℝ) (w : Env) :
    side d b (fun v => y v - z v) w = side d b y w - side d b z w := by
  simp only [side, branchInput, LogRatio.Tree.avg, Finset.sum_sub_distrib]; ring

/-- The child sum of a nonnegative function is nonnegative. -/
lemma side_nonneg (h : ∀ᵐ w ∂poisson d, 0 ≤ y w) : ∀ᵐ w ∂poisson d, 0 ≤ side d b y w := by
  filter_upwards [children_ae h] with w hw
  simp only [side, branchInput, LogRatio.Tree.avg]
  have := Finset.sum_nonneg (s := Finset.univ) fun i _ => hw b i
  positivity

/-- Both sides have the law of a Poisson mixture of iid copies of y. -/
lemma side_mixture (my : Measurable y) (b : Bool) :
    Mixture (poisson d) d 0 (side d b y) (childMessage y) := by
  have S := (root_step d 0 my).2
  cases b
  · exact S.copies.map_eq.trans S.mix
  · exact S.mix

/-- The child sum in the form used by the L² contraction, for any version z of it. -/
lemma side_smoothing (my : Measurable y) (e : z =ᵐ[poisson d] side d b y) :
    Branching.Smoothing (poisson d) d y z := by
  have S := (root_step d 0 my).2
  refine ⟨_, S.children, fun _ _ h => S.iid.indepFun h, ?_⟩
  rw [Mixture, Measure.map_congr e]
  exact side_mixture my b

/-- The operator is bounded on every L^p. -/
theorem side_lp (hd : 0 < (d:ℝ)) (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Bool) {y : Env → ℝ},
    Measurable y → MemLp y p (poisson d) → MemLp (side d b y) p (poisson d) ∧
      lpNorm (side d b y) p (poisson d) ≤ C * lpNorm y p (poisson d) := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨0, le_rfl, fun b y my _ => ⟨by simpa using (measurable_side my).aestronglyMeasurable,
      by simp⟩⟩
  have := countMoment_nonneg d p
  refine ⟨(countMoment d p + 1) / d, by positivity, fun b y my hy => ?_⟩
  have S := (root_step d 0 my).2
  exact sum_lp (side_mixture my b) (measurable_side my) S.measurable hd S.children hp hy

/-- The child sum preserves L^p. -/
lemma memLp_side (hd : 0 < (d:ℝ)) {p : ℕ} (my : Measurable y) (hy : MemLp y p (poisson d)) :
    MemLp (side d b y) p (poisson d) :=
  let ⟨_, _, h⟩ := side_lp hd p; (h b my hy).1

lemma integrable_side (hd : 0 < (d:ℝ)) (my : Measurable y) (hy : Integrable y (poisson d)) :
    Integrable (side d b y) (poisson d) :=
  memLp_one_iff_integrable.mp (by
    simpa using memLp_side (b := b) (p := 1) hd my (by simpa using memLp_one_iff_integrable.mpr hy))

/-- At even order p = k + 2 a centred function gains any factor c with d ≤ (c d)^p, up to a
multiple of its norm of order k. The smallest such c is d^(1/p - 1). -/
theorem side_sharp (hd : 0 < (d:ℝ)) {k : ℕ} (hk : Even k) {c : ℝ} (c0 : 0 ≤ c)
    (hc : (d:ℝ) ≤ (c*d)^(k+2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Bool) {y : Env → ℝ}, Measurable y → MemLp y (k+2 : ℕ) (poisson d) →
      (∫ w, y w ∂poisson d) = 0 → lpNorm (side d b y) (k+2 : ℕ) (poisson d) ≤
        c * lpNorm y (k+2 : ℕ) (poisson d) + C * lpNorm y k (poisson d) := by
  have := countMoment_nonneg d (k+3)
  refine ⟨2 * (countMoment d (k+3) + 1) / d, by positivity, fun b y my hy hz => ?_⟩
  have S := (root_step d 0 my).2
  exact sum_lp_centered (side_mixture my b) (measurable_side my) S.measurable hd S.children S.iid
    hk c0 hc hy hz

/-- The normalized child sum preserves means. -/
theorem integral_side (hd : 0 < (d:ℝ)) (my : Measurable y) (hy : Integrable y (poisson d)) :
    (∫ w, side d b y w ∂poisson d) = ∫ w, y w ∂poisson d := by
  have S := (root_step d 0 my).2
  have H := (side_mixture my b).hasSum_integral (measurable_side my).aemeasurable
    (fun i => (S.measurable i).aemeasurable) measurable_id (integrable_side hd my hy)
  have K := (hasSum_count d).mul_right ((∫ w, y w ∂poisson d) / d)
  rw [mul_div_cancel₀ _ hd.ne'] at K
  refine H.unique (K.congr_fun fun n => ?_)
  simp only [id, input, zero_add]
  rw [integral_div, integral_finsetSum _ fun i _ => (S.children i).integrable_iff.mpr hy]
  simp only [(S.children _).integral_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- On centered functions the normalized child sum multiplies second moments by 1/d. -/
theorem side_second (hd : 1 < (d:ℝ)) (my : Measurable y) (hy : MemLp y 2 (poisson d))
    (hz : (∫ w, y w ∂poisson d) = 0) :
    (∫ w, side d b y w ^ 2 ∂poisson d) = (∫ w, y w ^ 2 ∂poisson d) / d :=
  (side_smoothing my .rfl).contraction hd hy hz (memLp_side (p := 2) (by linarith) my hy)

/-- On centred functions the L² norm contracts by exactly 1/√d. -/
theorem lpNorm_side_two (hd : 1 < (d:ℝ)) (my : Measurable y) (hy : MemLp y 2 (poisson d))
    (hz : (∫ w, y w ∂poisson d) = 0) :
    lpNorm (side d b y) 2 (poisson d) = 1 / Real.sqrt d * lpNorm y 2 (poisson d) := by
  have sq {f : Env → ℝ} (hf : Measurable f) :
      lpNorm f 2 (poisson d) = Real.sqrt (∫ w, f w ^ 2 ∂poisson d) := by
    have := lpNorm_pow (μ := poisson d) (p := 2) two_ne_zero hf.aestronglyMeasurable
    simp only [sq_abs, Nat.cast_ofNat] at this
    rw [← this, Real.sqrt_sq lpNorm_nonneg]
  rw [sq (measurable_side my), sq my, side_second hd my hy hz, Real.sqrt_div' _ (by positivity)]
  ring

/-! ### Products of independent factors -/

/-- The product of independent functions has the product of the norms. -/
lemma lpNorm_mul_indep {f g : Env → ℝ} {p : ℕ} (hp : p ≠ 0) (mf : Measurable f) (mg : Measurable g)
    (ind : IndepFun f g (poisson d)) (hf : MemLp f p (poisson d)) (hg : MemLp g p (poisson d)) :
    MemLp (fun w => f w * g w) p (poisson d) ∧ lpNorm (fun w => f w * g w) p (poisson d) =
      lpNorm f p (poisson d) * lpNorm g p (poisson d) := by
  have I : Mean (poisson d) (fun w => |f w|^p * |g w|^p) _ := Mean.mul
    ⟨by simpa using hf.integrable_norm_pow hp, rfl⟩ ⟨by simpa using hg.integrable_norm_pow hp, rfl⟩
    (ind.comp (φ := fun x => |x|^p) (ψ := fun x => |x|^p) (by fun_prop) (by fun_prop))
  have mm : Measurable (fun w => f w * g w) := by fun_prop
  refine ⟨memLp_of_pow hp mm (by simpa only [abs_mul, mul_pow] using I.int), ?_⟩
  refine (pow_left_inj₀ lpNorm_nonneg (mul_nonneg lpNorm_nonneg lpNorm_nonneg) hp).mp ?_
  rw [mul_pow, lpNorm_pow hp mm.aestronglyMeasurable, lpNorm_pow hp mf.aestronglyMeasurable,
    lpNorm_pow hp mg.aestronglyMeasurable]
  simpa only [abs_mul, mul_pow] using I.eq

/-- A function read from the V-side alone. -/
def VSide (β : Env → ℝ) : Prop := ∃ φ : Env → ℝ, Measurable φ ∧ β = φ ∘ readAt (sideIndex true)

/-- The child sum over the V-side is a function of the V-side. -/
lemma vside_side (my : Measurable y) : VSide (side d true y) :=
  ⟨inputAt d 0 y, measurable_inputAt d 0 my, branchInput_eq d 0 true y⟩

/-- Functions of the V-side are closed under measurable operations. -/
lemma VSide.comp₂ {β γ : Env → ℝ} (h : VSide β) (k : VSide γ) {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) : VSide (fun w => f (β w) (γ w)) := by
  obtain ⟨φ, mφ, rfl⟩ := h
  obtain ⟨ψ, mψ, rfl⟩ := k
  exact ⟨fun w => f (φ w) (ψ w), hf.comp (mφ.prodMk mψ), rfl⟩

lemma VSide.measurable {β : Env → ℝ} (h : VSide β) : Measurable β := by
  obtain ⟨φ, mφ, rfl⟩ := h
  exact mφ.comp (measurable_readAt _)

/-- The two sides of the root are independent. -/
lemma VSide.indep {β : Env → ℝ} (h : VSide β) (my : Measurable y) :
    IndepFun β (side d false y) (poisson d) := by
  obtain ⟨φ, mφ, rfl⟩ := h
  rw [side, branchInput_eq]
  exact (indep_sides _ true).comp mφ (measurable_inputAt d 0 my)

/-- Independence of the two sides: no moment is lost in this product. -/
theorem lpNorm_vside_mul {β : Env → ℝ} (h : VSide β) (my : Measurable y) {p : ℕ} (hp : p ≠ 0)
    (hβ : MemLp β p (poisson d)) (hy : MemLp (side d false y) p (poisson d)) :
    MemLp (fun w => β w * side d false y w) p (poisson d) ∧
    lpNorm (fun w => β w * side d false y w) p (poisson d) =
      lpNorm β p (poisson d) * lpNorm (side d false y) p (poisson d) :=
  lpNorm_mul_indep hp h.measurable (measurable_side my) (h.indep my) hβ hy

/-! ### Families bounded in every L^p -/

variable {ι κ : Type*} {l : Filter ι} {u v : ι → Env → ℝ} {ω ω' : ι → ℝ}

/-- u = O(ω) along l in every L^p. The event in l may depend on p. -/
structure Tame (d : ℝ≥0) (l : Filter ι) (u : ι → Env → ℝ) (ω : ι → ℝ) : Prop where
  meas : ∀ i, Measurable (u i)
  mem : ∀ p : ℕ, ∀ᶠ i in l, MemLp (u i) p (poisson d)
  bd : ∀ p : ℕ, (fun i => lpNorm (u i) p (poisson d)) =O[l] ω

/-- Domination in L^p. -/
lemma lpNorm_mono_ae' {f : Env → ℝ} {g : Env → ℝ} {p : ENNReal} (hg : MemLp g p (poisson d))
    (hf : Measurable f) (h : ∀ᵐ w ∂poisson d, |f w| ≤ |g w|) :
    MemLp f p (poisson d) ∧ lpNorm f p (poisson d) ≤ lpNorm g p (poisson d) := by
  have m := hg.mono hf.aestronglyMeasurable h
  exact ⟨m, ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hf.aestronglyMeasurable h)⟩

/-- Products by Cauchy–Schwarz, at the cost of doubling the exponent. -/
lemma lpNorm_mul_le {f g : Env → ℝ} {p : ℕ} (hf : MemLp f (2*p : ℕ) (poisson d))
    (hg : MemLp g (2*p : ℕ) (poisson d)) :
    MemLp (fun w => f w * g w) p (poisson d) ∧
      lpNorm (fun w => f w * g w) p (poisson d) ≤
        lpNorm f (2*p : ℕ) (poisson d) * lpNorm g (2*p : ℕ) (poisson d) := by
  have : ENNReal.HolderTriple (2*p : ℕ) (2*p : ℕ) p := ⟨by
    push_cast
    rw [ENNReal.mul_inv (by simp) (by simp), ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]⟩
  have m : MemLp (fun w => f w * g w) p (poisson d) := MemLp.mul hf hg
  refine ⟨m, ?_⟩
  have := eLpNorm_smul_le_mul_eLpNorm (p := (2*p : ℕ)) (q := (2*p : ℕ)) (r := p)
    hf.aestronglyMeasurable hg.aestronglyMeasurable
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) this
  rwa [ENNReal.toReal_mul] at this

namespace Tame

/-- A larger order. -/
lemma weight (h : Tame d l u ω) (k : ω =O[l] ω') : Tame d l u ω' :=
  ⟨h.meas, h.mem, fun p => (h.bd p).trans k⟩

/-- Restriction to a finer filter or a subfamily. -/
lemma comp {l' : Filter κ} {φ : κ → ι} (h : Tame d l u ω) (k : Tendsto φ l' l) :
    Tame d l' (fun j => u (φ j)) (fun j => ω (φ j)) :=
  ⟨fun _ => h.meas _, fun p => k.eventually (h.mem p), fun p => (h.bd p).comp_tendsto k⟩

lemma mono_filter {l' : Filter ι} (h : Tame d l u ω) (k : l' ≤ l) : Tame d l' u ω :=
  h.comp (φ := id) k

/-- Tameness does not depend on the version. -/
lemma congr (h : Tame d l u ω) (mv : ∀ i, Measurable (v i))
    (e : ∀ᶠ i in l, u i =ᵐ[poisson d] v i) : Tame d l v ω := by
  refine ⟨mv, fun p => ?_, fun p => (h.bd p).congr' ?_ .rfl⟩
  · filter_upwards [h.mem p, e] with i hi he using (memLp_congr_ae he).mp hi
  · filter_upwards [e] with i he using congrArg ENNReal.toReal (eLpNorm_congr_ae he)

/-- Domination by a tame family. -/
lemma mono (h : Tame d l u ω) (mv : ∀ i, Measurable (v i))
    (e : ∀ᶠ i in l, ∀ᵐ w ∂poisson d, |v i w| ≤ |u i w|) : Tame d l v ω := by
  refine ⟨mv, fun p => ?_, fun p => (IsBigO.of_bound 1 ?_).trans (h.bd p)⟩
  · filter_upwards [h.mem p, e] with i hi he using (lpNorm_mono_ae' hi (mv i) he).1
  · filter_upwards [h.mem p, e] with i hi he
    simpa [abs_of_nonneg lpNorm_nonneg] using (lpNorm_mono_ae' hi (mv i) he).2

lemma neg (h : Tame d l u ω) : Tame d l (fun i w => - u i w) ω :=
  h.mono (fun i => (h.meas i).neg) (.of_forall fun i => .of_forall fun w => by simp)

/-- Enough to check exponents at least one. -/
lemma of_pos (hm : ∀ i, Measurable (u i))
    (h : ∀ p : ℕ, 1 ≤ p → ∀ᶠ i in l, MemLp (u i) p (poisson d))
    (k : ∀ p : ℕ, 1 ≤ p → (fun i => lpNorm (u i) p (poisson d)) =O[l] ω) : Tame d l u ω := by
  refine ⟨hm, fun p => ?_, fun p => ?_⟩ <;> rcases Nat.eq_zero_or_pos p with rfl | hp
  · filter_upwards [h 1 le_rfl] with i hi using hi.mono_exponent (by simp)
  · exact h p hp
  · simpa using isBigO_zero _ _
  · exact k p hp

/-- Sums of tame families. -/
lemma add (h : Tame d l u ω) (k : Tame d l v ω) : Tame d l (fun i w => u i w + v i w) ω := by
  refine of_pos (fun i => (h.meas i).add (k.meas i)) (fun p _ => ?_) (fun p hp => ?_)
  · filter_upwards [h.mem p, k.mem p] with i hi hk using hi.add hk
  · refine (IsBigO.of_bound 1 ?_).trans ((h.bd p).add (k.bd p))
    filter_upwards [h.mem p] with i hi
    have a := lpNorm_add_le (g := v i) hi (by exact_mod_cast hp)
    have n1 := lpNorm_nonneg (f := u i) (p := p) (μ := poisson d)
    have n2 := lpNorm_nonneg (f := v i) (p := p) (μ := poisson d)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg lpNorm_nonneg,
      abs_of_nonneg (by positivity)]
    exact a

lemma sub (h : Tame d l u ω) (k : Tame d l v ω) : Tame d l (fun i w => u i w - v i w) ω := by
  simpa only [sub_eq_add_neg] using h.add k.neg

/-- Products of tame families have the product order. -/
lemma mul (h : Tame d l u ω) (k : Tame d l v ω') :
    Tame d l (fun i w => u i w * v i w) (fun i => ω i * ω' i) := by
  refine ⟨fun i => (h.meas i).mul (k.meas i), fun p => ?_, fun p => ?_⟩
  · filter_upwards [h.mem (2*p), k.mem (2*p)] with i hi hk using (lpNorm_mul_le hi hk).1
  · refine (IsBigO.of_bound 1 ?_).trans ((h.bd (2*p)).mul (k.bd (2*p)))
    filter_upwards [h.mem (2*p), k.mem (2*p)] with i hi hk
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg lpNorm_nonneg,
      abs_of_nonneg (mul_nonneg lpNorm_nonneg lpNorm_nonneg)]
    exact (lpNorm_mul_le hi hk).2

/-- Constants of order ω form a tame family. -/
lemma const {c : ι → ℝ} (h : c =O[l] ω) : Tame d l (fun i _ => c i) ω := by
  refine of_pos (fun _ => measurable_const) (fun p _ => .of_forall fun i => memLp_const _)
    (fun p hp => ?_)
  refine h.norm_left.congr_left fun i => ?_
  rw [lpNorm_const' (by exact_mod_cast (by omega : p ≠ 0)) (by simp)]
  simp

/-- Multiplication by a bounded tame family does not change the order. -/
lemma mul_one (h : Tame d l u ω) (k : Tame d l v (fun _ => 1)) :
    Tame d l (fun i w => u i w * v i w) ω := by simpa using h.mul k

lemma one_mul (h : Tame d l u (fun _ => 1)) (k : Tame d l v ω) :
    Tame d l (fun i w => u i w * v i w) ω := by simpa using h.mul k

lemma pow (h : Tame d l u ω) (n : ℕ) : Tame d l (fun i w => u i w ^ n) (fun i => ω i ^ n) := by
  induction n with
  | zero => simpa using const (d := d) (isBigO_refl (fun _ : ι => (1:ℝ)) l)
  | succ n ih => simpa only [pow_succ] using ih.mul h

/-- A difference of products: u v - u' v' = (u - u') v + u' (v - v'). -/
lemma mul_sub_mul {u' v' : ι → Env → ℝ} (hu : Tame d l (fun i w => u i w - u' i w) ω)
    (hv : Tame d l (fun i w => v i w - v' i w) ω) (bv : Tame d l v (fun _ => 1))
    (bu : Tame d l u' (fun _ => 1)) : Tame d l (fun i w => u i w * v i w - u' i w * v' i w) ω := by
  convert (hu.mul_one bv).add (bu.one_mul hv) using 3
  ring

/-- Both child sums preserve the order. -/
lemma side (h : Tame d l u ω) (hd : 0 < (d:ℝ)) (b : Bool) :
    Tame d l (fun i => AmplitudeEdge.side d b (u i)) ω := by
  refine ⟨fun i => measurable_side (h.meas i), fun p => ?_, fun p => ?_⟩ <;>
    obtain ⟨C, C0, hC⟩ := side_lp (d := d) hd p
  · filter_upwards [h.mem p] with i hi using (hC b (h.meas i) hi).1
  · refine (IsBigO.of_bound C ?_).trans (h.bd p)
    filter_upwards [h.mem p] with i hi
    simpa [abs_of_nonneg lpNorm_nonneg] using (hC b (h.meas i) hi).2

lemma integrable (h : Tame d l u ω) : ∀ᶠ i in l, Integrable (u i) (poisson d) := by
  filter_upwards [h.mem 1] with i hi
  exact memLp_one_iff_integrable.mp (by simpa using hi)

/-- The means of a tame family have its order. -/
lemma integral (h : Tame d l u ω) : (fun i => ∫ w, u i w ∂poisson d) =O[l] ω := by
  refine (IsBigO.of_bound 1 (.of_forall fun i => ?_)).trans (h.bd 1)
  have := lpNorm_one_eq_integral_norm (h.meas i).aestronglyMeasurable (μ := poisson d)
  simp only [Nat.cast_one, _root_.one_mul]
  rw [this, Real.norm_eq_abs (∫ w, ‖u i w‖ ∂_),
    abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact norm_integral_le_integral_norm _

/-- An L^p estimate alone detects vanishing. -/
lemma tendsto (h : Tame d l u ω) (k : Tendsto ω l (𝓝 0)) (p : ℕ) :
    Tendsto (fun i => lpNorm (u i) p (poisson d)) l (𝓝 0) := (h.bd p).trans_tendsto k

/-- The order of a constant family is the order of the constants. -/
lemma ofFun {c : ι → ℝ} (h : Tame d l (fun i _ => c i) ω) : c =O[l] ω := by
  simpa using h.integral

end Tame
end SparseLaw.AmplitudeEdge
