module

public import SparseLaw.Edge.LinearStep
public import SparseLaw.Tree.BranchingLimit
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! Families of normalized messages in the edge regime.

With δ = m², τ = η/m and Y = X/m the stationary equation reads Y = s/(q + δ s t), where s = τ + S Y,
t = τ + S'Y and E Y = 1. We use the polynomial form q Y = s - δ s t Y. A family of solutions with
q → 1 and δ, τ → 0 is a `Sol`. At q = 1 and δ = τ = 0 the equation is Y = S Y, with the solution
W = `amplitude d`.

* `Sol.profile`: Y - W = S (Y - W) + O(|1-q| + δ + τ), so the contraction of S on centred functions
  gives Y = W + O(|1-q| + δ + τ) in every L^p.
* `Sol.cubic`: hence E[t Y Y] and E[s t Y] have the limit c = 1/(1-1/d). By `Sol.balance` the last mean
  is (1 - q + τ)/δ, and this is the cubic edge law.
* `Sol.lipschitz_q`: the difference of two solutions satisfies an exact linear system. The coefficient
  of δ' - δ is -t Y Y', whose mean -c is not zero, so `Admissible.solve` applies. The solution, with
  its parameter δ, is a Lipschitz function of q and τ. -/
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped NNReal
noncomputable section
namespace SparseLaw.AmplitudeEdge
open PoissonMoments Stationary Stationary.Tree

variable {ι κ : Type*} {l : Filter ι} {d : ℝ≥0}

/-- The shifted child sum τ + SY on the side b. -/
def arm (d : ℝ≥0) (b : Bool) (τ : ι → ℝ) (Y : ι → Env → ℝ) (i : ι) (w : Env) : ℝ :=
  τ i + side d b (Y i) w

/-- The factor q/(q + δ s t), written as the polynomial 1 - δ t Y. -/
def damp (d : ℝ≥0) (δ τ : ι → ℝ) (Y : ι → Env → ℝ) (i : ι) (w : Env) : ℝ :=
  1 - δ i * (arm d false τ Y i w * Y i w)

/-- The defining equation at one index. -/
def Equation (d : ℝ≥0) (q δ τ : ℝ) (Y : Env → ℝ) : Prop :=
  ∀ᵐ w ∂poisson d, q * Y w = (τ + side d true Y w) -
    δ * ((τ + side d true Y w) * ((τ + side d false Y w) * Y w))

/-- Normalized solutions along a filter on which q → 1 and δ, τ → 0, with every
moment bounded. -/
structure Sol (d : ℝ≥0) (l : Filter ι) (q δ τ : ι → ℝ) (Y : ι → Env → ℝ) : Prop where
  tame : Tame d l Y (fun _ => 1)
  nonneg : ∀ᶠ i in l, ∀ᵐ w ∂poisson d, 0 ≤ Y i w
  unit : ∀ᶠ i in l, (∫ w, Y i w ∂poisson d) = 1
  tq : Tendsto q l (𝓝 1)
  tδ : Tendsto δ l (𝓝 0)
  tτ : Tendsto τ l (𝓝 0)
  δn : ∀ᶠ i in l, 0 ≤ δ i
  τn : ∀ᶠ i in l, 0 ≤ τ i
  eq : ∀ᶠ i in l, Equation d (q i) (δ i) (τ i) (Y i)

variable {q δ τ q' δ' τ' ω : ι → ℝ} {Y Y' : ι → Env → ℝ}

lemma Sol.comp (H : Sol d l q δ τ Y) {l' : Filter κ} {φ : κ → ι} (k : Tendsto φ l' l) :
    Sol d l' (fun j => q (φ j)) (fun j => δ (φ j)) (fun j => τ (φ j)) (fun j => Y (φ j)) :=
  ⟨H.tame.comp k, k.eventually H.nonneg, k.eventually H.unit, H.tq.comp k, H.tδ.comp k,
    H.tτ.comp k, k.eventually H.δn, k.eventually H.τn, k.eventually H.eq⟩

lemma isBigO_of_abs {u v : ι → ℝ} (h : ∀ i, |u i| ≤ v i) : u =O[l] v :=
  IsBigO.of_bound 1 (.of_forall fun i => by
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (h i).trans (le_abs_self _))

/-- The mean of the equation, at one index. -/
lemma Equation.mean {q δ τ : ℝ} {Y : Env → ℝ} (E : Equation d q δ τ Y) (hd : 0 < (d:ℝ))
    (mY : Measurable Y) (iY : Integrable Y (poisson d))
    (iJ : Integrable (fun w => (τ + side d true Y w) * ((τ + side d false Y w) * Y w)) (poisson d)) :
    q * (∫ w, Y w ∂poisson d) = τ + (∫ w, Y w ∂poisson d) -
      δ * ∫ w, (τ + side d true Y w) * ((τ + side d false Y w) * Y w) ∂poisson d := by
  have S : Mean (poisson d) (side d true Y) (∫ w, Y w ∂poisson d) :=
    ⟨integrable_side hd mY iY, integral_side hd mY iY⟩
  rw [← integral_const_mul, integral_congr_ae E]
  exact (((mean_const τ).add S).sub ((Mean.mk iJ rfl).scale δ)).eq

/-- Pointwise consequences of the equation. -/
lemma pointwise {q δ s t y : ℝ} (hq : 0 < q) (hδ : 0 ≤ δ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (e : q * y = s - δ * (s * (t * y))) :
    0 < q + δ*s*t ∧ y = s/(q + δ*s*t) ∧ 1 - δ*(t*y) = q/(q + δ*s*t) ∧
    0 ≤ 1 - δ*(t*y) ∧ 1 - δ*(t*y) ≤ 1 ∧ q * y ≤ s := by
  have D : 0 < q + δ*s*t := by positivity
  have hy : y = s/(q + δ*s*t) := by rw [eq_div_iff D.ne']; linarith
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have hE : 1 - δ*(t*y) = q/(q + δ*s*t) := by rw [hy]; field_simp; ring
  refine ⟨D, hy, hE, by rw [hE]; positivity, ?_, ?_⟩
  · have : 0 ≤ δ*(t*y) := by positivity
    linarith
  · have : 0 ≤ δ*(s*(t*y)) := by positivity
    linarith

section one
variable (H : Sol d l q δ τ Y) (hd : 1 < (d:ℝ))
include H

/-- The arms are nonnegative, the damping factor lies in [0,1] and q Y ≤ s. -/
private lemma Sol.points : ∀ᶠ i in l, 0 < q i ∧ ∀ᵐ w ∂poisson d, 0 ≤ arm d true τ Y i w ∧
    0 ≤ damp d δ τ Y i w ∧ damp d δ τ Y i w ≤ 1 ∧ q i * Y i w ≤ arm d true τ Y i w := by
  filter_upwards [H.nonneg, H.τn, H.δn, H.tq.eventually (lt_mem_nhds zero_lt_one), H.eq]
    with i h ht hδ hq he
  refine ⟨hq, ?_⟩
  filter_upwards [side_nonneg (b := true) h, side_nonneg (b := false) h, he] with w a b e
  have s := add_nonneg ht a
  exact ⟨s, (pointwise hq hδ s (add_nonneg ht b) e).2.2.2⟩

omit H in
lemma measurable_arm {b : Bool} {i : ι} (h : Measurable (Y i)) : Measurable (arm d b τ Y i) :=
  measurable_const.add (measurable_side h)

include hd

lemma Sol.arm_tame (b : Bool) : Tame d l (arm d b τ Y) (fun _ => 1) :=
  (Tame.const (H.tτ.isBigO_one ℝ)).add (H.tame.side (by linarith) b)

/-- The damping factor is 1 up to the order of δ. -/
lemma Sol.damp_sub : Tame d l (fun i w => damp d δ τ Y i w - 1) δ := by
  convert ((Tame.const (isBigO_refl δ l)).mul_one ((H.arm_tame hd false).mul_one H.tame)).neg using 3
  unfold damp; ring

lemma Sol.damp_tame : Tame d l (damp d δ τ Y) (fun _ => 1) := by
  have h := ((H.damp_sub hd).weight (H.tδ.isBigO_one ℝ)).add
    (Tame.const (isBigO_refl (fun _ : ι => (1:ℝ)) l))
  simpa using h

/-- The mean of the equation: 1 - q + τ is δ times the cubic mean E[s t Y]. -/
lemma Sol.balance : ∀ᶠ i in l, 1 - q i + τ i =
    δ i * ∫ w, arm d true τ Y i w * (arm d false τ Y i w * Y i w) ∂poisson d := by
  have T := (H.arm_tame hd true).mul_one ((H.arm_tame hd false).mul_one H.tame)
  filter_upwards [H.eq, H.unit, H.tame.integrable, T.integrable] with i e u h k
  have := e.mean (by linarith) (H.tame.meas i) h k
  simp only [u] at this
  unfold arm
  linarith

/-! ### Comparison with the branching limit -/

/-- The distance of the parameters from the point q = 1, δ = τ = 0. -/
def defect (q δ τ : ι → ℝ) (i : ι) : ℝ := |1 - q i| + |δ i| + |τ i|

omit H hd in
lemma defect_orders : (fun i => 1 - q i) =O[l] defect q δ τ ∧ δ =O[l] defect q δ τ ∧
    τ =O[l] defect q δ τ := by
  refine ⟨isBigO_of_abs fun i => ?_, isBigO_of_abs fun i => ?_, isBigO_of_abs fun i => ?_⟩ <;>
  · have := abs_nonneg (1 - q i); have := abs_nonneg (δ i); have := abs_nonneg (τ i)
    unfold defect; linarith

omit hd in
lemma Sol.defect_zero : Tendsto (defect q δ τ) l (𝓝 0) := by
  unfold defect
  simpa using ((H.tq.const_sub 1).abs.add H.tδ.abs).add H.tτ.abs

/-- Y is W up to the order of the defect, in every L^p. -/
theorem Sol.profile : Tame d l (fun i w => Y i w - amplitude d w) (defect q δ τ) := by
  have L := amplitude_limit hd
  obtain ⟨oq, oδ, oτ⟩ := defect_orders (l := l) (q := q) (δ := δ) (τ := τ)
  have R := ((Tame.const (d := d) oτ).add ((Tame.const oq).mul_one H.tame)).sub
    ((Tame.const oδ).mul_one ((H.arm_tame hd true).mul_one ((H.arm_tame hd false).mul_one H.tame)))
  refine Tame.absorb hd (fun i => (H.tame.meas i).sub L.meas)
    (H.tame.sub (amplitude_tame hd)).mem R ?_ ?_
  · filter_upwards [H.unit, H.tame.integrable] with i u h
    rw [integral_sub h (L.square.integrable one_le_two), u, L.unit, sub_self]
  · filter_upwards [H.eq] with i e
    filter_upwards [e, L.fixed] with w e f
    have f : amplitude d w = side d true (amplitude d) w := f
    rw [side_sub, ← f]
    unfold arm
    linear_combination e

/-- The arms are the child sums of W up to the order of the defect. -/
lemma Sol.arm_profile (b : Bool) : Tame d l
    (fun i w => arm d b τ Y i w - side d b (amplitude d) w) (defect q δ τ) :=
  ((Tame.const defect_orders.2.2).add ((H.profile hd).side (by linarith) b)).congr
    (fun i => (measurable_arm (H.tame.meas i)).sub (measurable_side (amplitude_limit hd).meas))
    (.of_forall fun i => .of_forall fun w => by simp only [arm, side_sub]; ring)

/-- The cubic mean. If V and Z are close to W, then E[t V Z] is close to E[S'W · W²] = 1/(1-1/d). -/
theorem Sol.cubic {V Z : ι → Env → ℝ} {ω : ι → ℝ} (o : defect q δ τ =O[l] ω)
    (TV : Tame d l V (fun _ => 1)) (TZ : Tame d l Z (fun _ => 1))
    (dV : Tame d l (fun i w => V i w - amplitude d w) ω)
    (dZ : Tame d l (fun i w => Z i w - amplitude d w) ω) :
    (fun i => (∫ w, arm d false τ Y i w * (V i w * Z i w) ∂poisson d) - 1/(1-1/(d:ℝ)))
      =O[l] ω := by
  simpa using cubic_moment hd (a := fun _ => 1) (isBigO_refl _ _) TV TZ
    (by simpa using (H.arm_profile hd false).weight o) (by simpa using dV) (by simpa using dZ)
    ((H.arm_tame hd false).mul_one (TV.mul_one TZ)).integrable

/-- The cubic law with its rate: (1 - q + τ)/δ is 1/(1-1/d) up to the order of the defect. -/
theorem Sol.cubic_rate : (fun i => (∫ w, arm d true τ Y i w * (arm d false τ Y i w * Y i w)
    ∂poisson d) - 1/(1-1/(d:ℝ))) =O[l] defect q δ τ := by
  have s : Tame d l (fun i w => arm d true τ Y i w - amplitude d w) (defect q δ τ) :=
    (H.arm_profile hd true).congr
      (fun i => (measurable_arm (H.tame.meas i)).sub (amplitude_limit hd).meas)
      (.of_forall fun i => (amplitude_limit hd).fixed.mono fun w h => congrArg _ h.symm)
  simpa only [mul_left_comm] using
    H.cubic hd (isBigO_refl _ _) (H.arm_tame hd true) H.tame s (H.profile hd)

end one

/-! ### The difference system -/

/-- Coefficient of S (Y' - Y) in the difference of two solutions. -/
def coefA (d : ℝ≥0) (δ τ q' δ' τ' : ι → ℝ) (Y Y' : ι → Env → ℝ) (i : ι) (w : Env) : ℝ :=
  1 / q' i * (damp d δ τ Y i w * damp d δ' τ' Y' i w)

/-- Coefficient of S' (Y' - Y). -/
def coefB (δ' : ι → ℝ) (Y Y' : ι → Env → ℝ) (i : ι) (w : Env) : ℝ :=
  - (δ' i * (Y i w * Y' i w))

/-- Response to δ. -/
def coefD (d : ℝ≥0) (τ : ι → ℝ) (Y Y' : ι → Env → ℝ) (i : ι) (w : Env) : ℝ :=
  - (arm d false τ Y i w * (Y i w * Y' i w))

/-- Response to q. -/
def coefQ (d : ℝ≥0) (q' δ' τ' : ι → ℝ) (Y Y' : ι → Env → ℝ) (i : ι) (w : Env) : ℝ :=
  - (1 / q' i * (Y i w * damp d δ' τ' Y' i w))

section two
variable (H : Sol d l q δ τ Y) (H' : Sol d l q' δ' τ' Y') (hd : 1 < (d:ℝ))
include H H'

/-- The exact linear equation of the difference of two solutions. -/
theorem Sol.difference : ∀ᶠ i in l, ∀ᵐ w ∂poisson d, Y' i w - Y i w =
    coefA d δ τ q' δ' τ' Y Y' i w * side d true (fun v => Y' i v - Y i v) w +
    coefB δ' Y Y' i w * side d false (fun v => Y' i v - Y i v) w +
    (δ' i - δ i) * coefD d τ Y Y' i w + (q' i - q i) * coefQ d q' δ' τ' Y Y' i w +
    (τ' i - τ i) * (coefA d δ τ q' δ' τ' Y Y' i w + coefB δ' Y Y' i w) := by
  filter_upwards [H.eq, H'.eq, H'.tq.eventually_ne one_ne_zero] with i h h' ne
  filter_upwards [h, h'] with w e e'
  simp only [side_sub, coefA, coefB, coefD, coefQ, damp, arm]
  field_simp
  linear_combination (1 - δ i * ((τ i + side d false (Y i) w) * Y i w)) * e' -
    (1 - δ' i * ((τ' i + side d false (Y' i) w) * Y' i w)) * e

include hd

lemma Sol.coefD_tame : Tame d l (coefD d τ Y Y') (fun _ => 1) :=
  ((H.arm_tame hd false).mul_one (H.tame.mul_one H'.tame)).neg

omit H hd in
lemma Sol.inv_tame : Tame d l (fun i _ => 1 / q' i) (fun _ => 1) := by
  have := H'.tq.inv₀ one_ne_zero
  simp only [one_div]
  exact Tame.const (this.isBigO_one ℝ)

lemma Sol.coefQ_tame : Tame d l (coefQ d q' δ' τ' Y Y') (fun _ => 1) :=
  ((H'.inv_tame).mul_one (H.tame.mul_one (H'.damp_tame hd))).neg

lemma Sol.coefA_tame : Tame d l (coefA d δ τ q' δ' τ' Y Y') (fun _ => 1) :=
  (H'.inv_tame).mul_one ((H.damp_tame hd).mul_one (H'.damp_tame hd))

omit hd in
lemma Sol.coefB_tame : Tame d l (coefB δ' Y Y') (fun _ => 1) :=
  ((Tame.const (H'.tδ.isBigO_one ℝ)).mul_one (H.tame.mul_one H'.tame)).neg

/-- The difference equation satisfies the hypotheses of the contraction, with the scalar δ' - δ or
another one whose response g has a mean away from zero. -/
lemma Sol.admissible {g : ι → Env → ℝ} (hg : Tame d l g (fun _ => 1))
    (hm : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, c ≤ |∫ w, g i w ∂poisson d|) :
    Admissible d l (coefA d δ τ q' δ' τ' Y Y') (coefB δ' Y Y') g := by
  have s1 : 1 < Real.sqrt d := Real.lt_sqrt_of_sq_lt (by simpa using hd)
  have iq : Tendsto (fun i => 1 / q' i) l (𝓝 1) := by
    simpa using H'.tq.inv₀ one_ne_zero
  refine ⟨(H.coefA_tame H' hd).meas, (H.coefB_tame H').meas,
    ⟨(1+Real.sqrt d)/2, by positivity, ?_, ?_⟩, ⟨fun i => 1 / q' i, ?_⟩, ?_, hg, hm⟩
  · rw [div_lt_one (by positivity)]; linarith
  · filter_upwards [H.points, H'.points, iq.eventually (gt_mem_nhds
      (show 1 < (1+Real.sqrt d)/2 by linarith))] with i h h' hi
    filter_upwards [h.2, h'.2] with w ⟨_, a, b, _⟩ ⟨_, a', b', _⟩
    have q0 : 0 ≤ 1 / q' i := one_div_nonneg.mpr h'.1.le
    rw [coefA, abs_of_nonneg (mul_nonneg q0 (mul_nonneg a a'))]
    exact (mul_le_of_le_one_right q0 ((mul_le_of_le_one_left a' b).trans b')).trans hi.le
  · have T := H'.inv_tame.one_mul (((H.damp_sub hd).weight (ω' := fun i => |δ i| + |δ' i|)
      (isBigO_of_abs fun i => le_add_of_nonneg_right (abs_nonneg _))).mul_sub_mul
      ((H'.damp_sub hd).weight (isBigO_of_abs fun i => le_add_of_nonneg_left (abs_nonneg _)))
      (H'.damp_tame hd) (Tame.const (isBigO_refl _ _)))
    refine (T.tendsto (by simpa using H.tδ.abs.add H'.tδ.abs) 2).congr fun i => ?_
    congr 1
    funext w
    unfold coefA; ring
  · let β := fun i w => 4 * δ' i * (arm d true τ Y i w * arm d true τ' Y' i w)
    have T : Tame d l β δ' := (Tame.const ((isBigO_refl _ _).const_mul_left 4)).mul_one
      ((H.arm_tame hd true).mul_one (H'.arm_tame hd true))
    refine ⟨β, fun i => (vside_side (H.tame.meas i)).comp₂ (vside_side (H'.tame.meas i))
      (f := fun x y => 4 * δ' i * ((τ i + x) * (τ' i + y))) (by unfold Function.uncurry; fun_prop),
      T.mem, T.tendsto H'.tδ, ?_⟩
    have half := lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)
    filter_upwards [H.points, H'.points, H'.δn, H.nonneg, H'.nonneg, H.tq.eventually half,
      H'.tq.eventually half] with i h h' hδ hn hn' hq hq'
    filter_upwards [h.2, h'.2, hn, hn'] with w ⟨a, _, _, b⟩ ⟨a', _, _, b'⟩ y0 y0'
    dsimp only [β, coefB]
    rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    calc δ' i * (Y i w * Y' i w)
        ≤ δ' i * ((2 * arm d true τ Y i w) * (2 * arm d true τ' Y' i w)) := by
          gcongr <;> nlinarith
      _ = _ := by ring

/-- The response to δ has mean near -1/(1-1/d), so it stays away from zero. -/
lemma Sol.meanD : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, c ≤ |∫ w, coefD d τ Y Y' i w ∂poisson d| := by
  let ω := fun i => |defect q δ τ i| + |defect q' δ' τ' i|
  have o : defect q δ τ =O[l] ω := isBigO_of_abs fun i => le_add_of_nonneg_right (abs_nonneg _)
  have o' : defect q' δ' τ' =O[l] ω := isBigO_of_abs fun i => le_add_of_nonneg_left (abs_nonneg _)
  have lim := (H.cubic hd o H.tame H'.tame ((H.profile hd).weight o)
    ((H'.profile hd).weight o')).trans_tendsto
      (by simpa [ω] using H.defect_zero.abs.add H'.defect_zero.abs)
  have c1 : 1 < 1/(1-1/(d:ℝ)) := one_lt_one_div
    (sub_pos.mpr ((div_lt_one (by linarith)).mpr hd)) (sub_lt_self 1 (by positivity))
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [lim.eventually (lt_mem_nhds (sub_neg.mpr c1))] with i h
  simp only [coefD, integral_neg, abs_neg]
  exact (by linarith : (1:ℝ) ≤ _).trans (le_abs_self _)

/-- Lipschitz dependence with q prescribed: δ and Y are controlled by q and τ. -/
theorem Sol.lipschitz_q (kq : (fun i => q' i - q i) =O[l] ω) (kτ : (fun i => τ' i - τ i) =O[l] ω) :
    Tame d l (fun i w => Y' i w - Y i w) ω ∧ (fun i => δ' i - δ i) =O[l] ω := by
  have A := H.admissible H' hd (H.coefD_tame H' hd) (H.meanD H' hd)
  refine A.solve (f := fun i w => (q' i - q i) * coefQ d q' δ' τ' Y Y' i w +
    (τ' i - τ i) * (coefA d δ τ q' δ' τ' Y Y' i w + coefB δ' Y Y' i w)) hd
    ⟨fun i => (H'.tame.meas i).sub (H.tame.meas i), fun p => ?_, ?_, ?_⟩ ?_
  · filter_upwards [H.tame.mem p, H'.tame.mem p] with i a b using b.sub a
  · filter_upwards [H.unit, H'.unit, H.tame.integrable, H'.tame.integrable] with i u u' h h'
    rw [integral_sub h' h, u, u', sub_self]
  · filter_upwards [H.difference H'] with i h
    filter_upwards [h] with w hw
    rw [hw]; ring
  · exact ((Tame.const kq).mul_one (H.coefQ_tame H' hd)).add
      ((Tame.const kτ).mul_one ((H.coefA_tame H' hd).add (H.coefB_tame H')))

end two
end SparseLaw.AmplitudeEdge
