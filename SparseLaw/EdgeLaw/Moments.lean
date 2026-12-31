module

public import SparseLaw.Tree.MomentNorm
public import SparseLaw.Tree.Representation
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! Messages: normalized laws realized on the Poisson tree, with bounds on all their moments.

A normalized law a on [0,∞) has mean one and solves Y = s/(q + δ s t) in law. A `Message` is a function X
on the Poisson tree with such a law. Its update `next` is again a message, with the same law and the
same parameters. Since q Y ≤ s = τ + S X, the contraction `momentNorm_step` bounds every moment norm
of a message, once this norm is known to be finite. The bound is uniform over all messages with
q ≥ r > 1/√d and τ ≤ 1 (`uniform`).

Finiteness is `moments`. Write X = A + (X - A) with A = min(X,N). The update is concave in s, so it has a
linear majorant Y ≤ φ(t) (c + S X). Since E Y = 1 ≤ E s, there is one with E φ(t) ≤ 1
(`exists_majorant`). The part of S (X - A) then has a mean of at most E (X - A) = E (Y - min(Y,N)), as Y has
the law of X. This is just what truncating Y at N removes, so min(Y,N) has at most the moments of
(c + S A)/q (`truncate`). Hence the moment norms of min(X,N) contract to bounds that do not depend
on N. -/
open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.EdgeLaw
open PoissonLaw PoissonMoments Stationary Stationary.Tree AmplitudeEdge

/-- A normalized solution in law. No realization on a tree and no higher moment is assumed. -/
structure Normalized (d : ℝ≥0) (q δ τ : ℝ) (a : RealLaw) : Prop where
  nonneg : ∀ᵐ x ∂a.law, 0 ≤ x
  mean : Mean a.law (fun x => x) 1
  equation : (inputPair d τ a).map (update q δ) = a.law

variable {d : ℝ≥0} {q δ τ r : ℝ} {a : RealLaw} {X : Env → ℝ}

/-- One update, from the message X of all children. -/
def next (d : ℝ≥0) (q δ τ : ℝ) (X : Env → ℝ) (w : Env) : ℝ :=
  update q δ (τ + side d false X w, τ + side d true X w)

lemma next_law (mX : Measurable X) : MeasurePreserving (next d q δ τ X) (poisson d)
    ((inputPair d τ ⟨(poisson d).map X, inferInstance⟩).map (update q δ)) := by
  have m := (measurable_branchInput d τ mX false).prodMk (measurable_branchInput d τ mX true)
  have e : next d q δ τ X = update q δ ∘ fun w =>
      (branchInput offspring d τ false X w, branchInput offspring d τ true X w) := by
    funext w; simp only [next, Function.comp_apply, branchInput_side]
  rw [e, ← (root_step d τ mX).1, Measure.map_map (measurable_update q δ) m]
  exact ⟨(measurable_update q δ).comp m, rfl⟩

lemma Normalized.next (H : Normalized d q δ τ a) (R : Realizes d a X) :
    Realizes d a (next d q δ τ X) := by
  obtain ⟨ν, _⟩ := a
  obtain ⟨mX, rfl⟩ := R
  simpa only [H.equation] using next_law (d := d) (q := q) (δ := δ) (τ := τ) mX

/-- A normalized law with parameters q ≥ r > 1/√d, δ ≥ 0 and 0 ≤ τ ≤ cap, and a realization X. -/
structure Message (d : ℝ≥0) (r : ℝ) (cap : ℝ := 1) where
  (q δ τ : ℝ) (a : RealLaw) (X : Env → ℝ)
  law : Normalized d q δ τ a
  real : Realizes d a X
  hd : 1 < (d:ℝ)
  hr : 1/√(d:ℝ) < r
  qr : r ≤ q
  δ0 : 0 ≤ δ
  τ0 : 0 ≤ τ
  τ1 : τ ≤ cap

namespace Message
variable {cap : ℝ} (M : Message d r cap)

/-- The updated message. It has the same law and the same parameters. -/
def next : Message d r cap := { M with X := EdgeLaw.next d M.q M.δ M.τ M.X, real := M.law.next M.real }

/-- The input s (for `true`) or t (for `false`) at the root. -/
def input (b : Bool) (w : Env) : ℝ := M.τ + side d b M.X w

/-- Inputs are measurable. -/
lemma measurable_input (b : Bool) : Measurable (M.input b) :=
  (measurable_side M.real.measurable).const_add _

lemma next_eq (w : Env) :
    M.next.X w = M.input true w / (M.q + M.δ * M.input false w * M.input true w) := rfl

include M in
/-- The degree is positive. -/
lemma dp : 0 < (d:ℝ) := one_pos.trans M.hd
include M in
/-- The lower bound of q is positive. -/
lemma r0 : 0 < r := (by positivity : 0 ≤ 1/√(d:ℝ)).trans_lt M.hr
lemma q0 : 0 < M.q := M.r0.trans_le M.qr

/-- Messages are nonnegative and have mean one. -/
lemma pos : ∀ᵐ w ∂poisson d, 0 ≤ M.X w := M.real.quasiMeasurePreserving.ae M.law.nonneg
lemma unit : Mean (poisson d) M.X 1 := (mean_comp M.real measurable_id).mpr M.law.mean

/-- The inputs are nonnegative. -/
lemma nonneg : ∀ᵐ w ∂poisson d, 0 ≤ M.input true w ∧ 0 ≤ M.input false w := by
  filter_upwards [side_nonneg (b := true) M.pos, side_nonneg (b := false) M.pos] with w s t
  exact ⟨add_nonneg M.τ0 s, add_nonneg M.τ0 t⟩

/-- The next message is at most s/q. -/
lemma next_le : ∀ᵐ w ∂poisson d, 0 ≤ M.next.X w ∧ M.q * M.next.X w ≤ M.input true w := by
  filter_upwards [M.next.pos, M.nonneg] with w y ⟨s, t⟩
  have := M.δ0
  have := M.q0
  rw [next_eq, mul_div_assoc', div_le_iff₀ (by positivity)]
  refine ⟨y, ?_⟩
  linarith [mul_nonneg s (by positivity : 0 ≤ M.δ * M.input false w * M.input true w)]

/-- The child sum preserves the mean. -/
lemma mean_side {Y : Env → ℝ} (hd : 0 < (d:ℝ)) (mY : Measurable Y) {m : ℝ} (h : Mean (poisson d) Y m)
    (b : Bool) : Mean (poisson d) (side d b Y) m :=
  ⟨integrable_side hd mY h.int, (integral_side hd mY h.int).trans h.eq⟩

/-- Both inputs have mean 1 + τ. -/
lemma input_mean (b : Bool) : Mean (poisson d) (M.input b) (M.τ + 1) :=
  (mean_const _).add (mean_side M.dp M.real.measurable M.unit b)

/-- The two inputs are independent. -/
lemma indep : IndepFun (M.input true) (M.input false) (poisson d) :=
  ((vside_side M.real.measurable).indep M.real.measurable).comp (measurable_const_add M.τ)
    (measurable_const_add M.τ)

/-! ### All moments are finite -/

/-- A linear majorant of the update, Y ≤ φ(t) (c + S X) with φ ≤ 1/q and E φ(t) ≤ 1.

For every u ≥ 0 we have Y = s/(q + δ s t) ≤ (s + u) φ(t) with φ(t) = 1/(q + δ u t). If E φ(t) were larger
than one for every u, then the mean of Y would exceed the mean 1 + τ of s. -/
lemma exists_majorant : ∃ (c : ℝ) (φ : ℝ → ℝ), 0 ≤ c ∧ Measurable φ ∧
    (∫ w, φ (M.input false w) ∂poisson d) ≤ 1 ∧ ∀ᵐ w ∂poisson d,
      (0 ≤ φ (M.input false w) ∧ φ (M.input false w) ≤ M.q⁻¹) ∧
        M.next.X w ≤ φ (M.input false w) * (c + side d true M.X w) := by
  have q0 := M.q0
  have δ0 := M.δ0
  have mφ (u : ℝ) : Measurable fun t => 1/(M.q + M.δ*u*t) := by fun_prop
  obtain ⟨u, u0, hu⟩ : ∃ u, 0 ≤ u ∧ (∫ w, 1/(M.q + M.δ*u*M.input false w) ∂poisson d) ≤ 1 := by
    by_contra! h
    -- s and t have the law ν, and E Y is the mean of s ψ(s)
    let ν := (mixture d M.τ M.a).law
    have I (b : Bool) : MeasurePreserving (M.input b) (poisson d) ν := M.real.input M.τ b
    let ψ (s : ℝ) := ∫ t, 1/(M.q + M.δ*s*t) ∂ν
    have hψ (s : ℝ) (s0 : 0 ≤ s) : 1 < ψ s := (h s s0).trans_eq
      ((mean_comp (I false) (mφ s)).mp ⟨.of_integral_ne_zero (by linarith [h s s0]), rfl⟩).eq.symm
    have y1 : Mean (ν.prod ν) (update M.q M.δ) 1 :=
      (mean_comp ⟨measurable_update M.q M.δ, M.law.equation⟩ measurable_id).mpr M.law.mean
    have y2 : Mean ν (fun s => s * ψ s) 1 := by
      have e (s : ℝ) : (∫ t, update M.q M.δ (t, s) ∂ν) = s * ψ s := by
        rw [← integral_const_mul]; simp only [update]; ring_nf
      simp only [← e]
      exact ⟨y1.int.integral_prod_right, (integral_prod_symm _ y1.int).symm.trans y1.eq⟩
    have s1 := (mean_comp (I true) measurable_id).mp (M.input_mean true)
    have s0 : ∀ᵐ s ∂ν, 0 ≤ s := by
      rw [← (I true).map_eq, ae_map_iff (I true).aemeasurable measurableSet_Ici]
      exact M.nonneg.mono fun w h => h.1
    have le : ∀ᵐ s ∂ν, s ≤ s * ψ s := s0.mono fun s h => le_mul_of_one_le_right h (hψ s h).le
    have e := (integral_eq_iff_of_ae_le s1.int y2.int le).mp (by linarith [s1.eq, y2.eq, s1.le y2 le, M.τ0])
    have z : (∫ s, id s ∂ν) = 0 := integral_eq_zero_of_ae ((s0.and e).mono fun s ⟨h, e⟩ => by
      have := hψ s h
      simp only [Pi.zero_apply, id_eq] at e ⊢
      nlinarith)
    linarith [s1.eq, M.τ0]
  refine ⟨M.τ + u, _, add_nonneg M.τ0 u0, mφ u, hu, ?_⟩
  filter_upwards [M.nonneg] with w ⟨s0, t0⟩
  refine ⟨⟨by positivity, (one_div _).trans_le (inv_anti₀ q0 (le_add_of_nonneg_right (by positivity)))⟩, ?_⟩
  rw [next_eq, one_div_mul_eq_div]
  change _ ≤ (M.τ + u + side d true M.X w) / _
  rw [add_right_comm, show M.τ + side d true M.X w = M.input true w from rfl]
  generalize M.input true w = s at *
  generalize M.input false w = t at *
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ u*M.q + M.δ*t*s*s := by positivity
  linarith

/-- If 0 ≤ Y ≤ V + e, then the truncation of Y at N has at most the moments of V, up to a multiple of the
excess of e over the truncated part Y - min Y N. This is the tangent line of x^p at min Y N. -/
lemma truncate {V e Y N : ℝ} (V0 : 0 ≤ V) (e0 : 0 ≤ e) (Y0 : 0 ≤ Y) (N0 : 0 < N) (h : Y ≤ V + e) (p : ℕ) :
    min Y N ^ (p+1) ≤ V^(p+1) + (p+1)*N^p * (e - (Y - min Y N)) := by
  rcases Y0.eq_or_lt with rfl | Y0
  · simp only [min_eq_left N0.le, sub_self, sub_zero, zero_pow p.succ_ne_zero]; positivity
  have m0 : 0 < min Y N := lt_min Y0 N0
  have B := one_add_mul_le_pow (a := V/min Y N - 1) (by linarith [div_nonneg V0 m0.le]) (p+1)
  rw [add_sub_cancel, div_pow, le_div_iff₀ (by positivity)] at B
  have B : min Y N ^ (p+1) + (p+1)*min Y N^p * (V - min Y N) ≤ V^(p+1) := by
    refine le_of_eq_of_le ?_ B
    push_cast; field_simp; ring
  have : min Y N^p * (min Y N - V) ≤ N^p * (e - (Y - min Y N)) := by
    rcases le_total Y N with y | y
    · simp only [min_eq_left y, sub_self, sub_zero]
      exact mul_le_mul_of_nonneg (pow_le_pow_left₀ Y0.le y p) (by linarith) (by positivity) e0
    · simp only [min_eq_right y]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ (p:ℝ)+1)]

/-- A moment norm depends only on the law. -/
lemma momentNorm_next {f : ℝ → ℝ} (mf : Measurable f) (κ : ℝ) (n : ℕ) :
    momentNorm d κ n (fun w => f (M.next.X w)) = momentNorm d κ n (fun w => f (M.X w)) := by
  have (N : Message d r cap) (p : ℕ) : lpNorm (fun w => f (N.X w)) p (poisson d) = lpNorm f p N.a.law :=
    congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving mf.aestronglyMeasurable N.real)
  simp only [AmplitudeEdge.momentNorm, this]; rfl

/-- A message has moments of all orders. -/
theorem moments (n : ℕ) : MemLp M.X (2*n+2 : ℕ) (poisson d) := by
  obtain ⟨ρ, h1, h2⟩ := exists_between (M.hr.trans_le M.qr)
  obtain ⟨κ, C, κ0, C0, G⟩ := momentNorm_step M.hd h1 n
  obtain ⟨c, φ, c0, mφ, φ1, H⟩ := M.exists_majorant
  have q0 := M.q0
  have mX := M.real.measurable
  have mA (N : ℕ) : Measurable fun w => min (M.X w) N := mX.min measurable_const
  have cut (N : ℕ) {p : ENNReal} : MemLp (fun w => min (M.X w) N) p (poisson d) :=
    .of_bound (mA N).aestronglyMeasurable N (M.pos.mono fun w h =>
      (Real.norm_of_nonneg (le_min h N.cast_nonneg)).trans_le (min_le_right _ _))
  have key (N : ℕ) (N0 : 0 < (N:ℝ)) : momentNorm d κ n (fun w => min (M.X w) N) ≤ C*(c+1)/(M.q-ρ) := by
    set A := fun w => min (M.X w) N
    let V := fun w => M.q⁻¹ * (c + side d true A w)
    have A0 : ∀ᵐ w ∂poisson d, 0 ≤ A w := M.pos.mono fun w h => le_min h N0.le
    have mV : Measurable V := ((measurable_side (mA N)).const_add c).const_mul _
    have hV {p : ℕ} : MemLp V p (poisson d) :=
      ((memLp_const c).add (memLp_side M.dp (mA N) (cut N))).const_mul _
    have V0 : ∀ᵐ w ∂poisson d, 0 ≤ V w := (side_nonneg A0).mono fun w h => by positivity
    -- the error φ(t) S (X - A) has a mean of at most E (X - A) = E (Y - min Y N)
    have D : Mean (poisson d) (fun w => M.X w - A w) _ := ⟨M.unit.int.sub ((cut N).integrable le_rfl), rfl⟩
    have D0 : ∀ᵐ w ∂poisson d, 0 ≤ M.X w - A w := .of_forall fun w => sub_nonneg.mpr (min_le_left _ _)
    have F := (mean_comp M.next.real (g := fun x => x - min x N) (by fun_prop)).mpr
      ((mean_comp M.real (g := fun x => x - min x N) (by fun_prop)).mp D)
    have iφ : Integrable (fun w => φ (M.input false w)) (poisson d) :=
      .of_bound (mφ.comp (M.measurable_input false)).aestronglyMeasurable M.q⁻¹
        (H.mono fun w h => (Real.norm_of_nonneg h.1.1).trans_le h.1.2)
    have E := (Mean.mk iφ rfl).mul (mean_side M.dp (mX.sub (mA N)) D true)
      ((((vside_side (mX.sub (mA N))).indep mX).symm).comp (mφ.comp (measurable_const_add M.τ)) measurable_id)
    have E1 := mul_le_of_le_one_left (integral_nonneg_of_ae D0) φ1
    have norm (j : ℕ) : lpNorm (fun w => min (M.next.X w) N) (2*j+2 : ℕ) (poisson d) ≤
        lpNorm V (2*j+2 : ℕ) (poisson d) := by
      have ev : Even (2*j+2) := ⟨j+1, by omega⟩
      refine le_of_pow_le_pow_left₀ (by omega : 2*j+2 ≠ 0) lpNorm_nonneg ?_
      rw [lpNorm_pow (by omega) (M.next.real.measurable.min measurable_const).aestronglyMeasurable,
        lpNorm_pow (by omega) mV.aestronglyMeasurable]
      simp only [ev.pow_abs]
      have R := (Mean.mk (μ := poisson d) (X := fun w => V w ^ (2*j+2))
        (integrable_pow_of_memLp hV le_rfl) rfl).add ((E.sub F).scale (((2*j+1 : ℕ)+1)*N^(2*j+1)))
      refine (integral_mono_of_nonneg (.of_forall fun w => ev.pow_nonneg _) R.int ?_).trans
        (R.eq.trans_le (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (sub_nonpos.mpr E1))))
      filter_upwards [H, V0, side_nonneg (b := true) D0, side_nonneg (b := true) A0, M.next.pos]
        with w ⟨⟨φ0, φq⟩, h⟩ V0 S0 A0 Y0
      refine truncate V0 (mul_nonneg φ0 S0) Y0 N0 (h.trans ?_) (2*j+1)
      have := mul_le_mul_of_nonneg_right φq (add_nonneg c0 A0)
      rw [side_sub]
      linarith!
    have g := G (mA N) mV (cut N) q0.le c0 A0 (V0.mono fun w h => ⟨h, (mul_inv_cancel_left₀ q0.ne' _).le⟩)
    have a1 := (Mean.mk ((cut N).integrable le_rfl) rfl).le M.unit (.of_forall fun w => min_le_left _ _)
    have := mul_le_mul_of_nonneg_left ((momentNorm_next M (f := fun x => min x N) (by fun_prop) κ n).symm.trans_le
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (norm j) (by positivity))) q0.le
    rw [le_div_iff₀ (by linarith)]
    linarith! [mul_le_mul_of_nonneg_left a1 C0]
  -- let N → ∞ by Fatou's lemma
  refine (Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun (N : ℕ) w => min (M.X w) N)
    (C := ENNReal.ofReal ((κ^n)⁻¹ * (C*(c+1)/(M.q-ρ)))) ?_ (fun N => (mA N).aestronglyMeasurable)
      mX.aestronglyMeasurable (.of_forall fun w => tendsto_const_nhds.congr' ?_)).trans_lt ENNReal.ofReal_lt_top
  · filter_upwards [eventually_gt_atTop 0] with N N0
    rw [← ofReal_lpNorm (cut N)]
    exact ENNReal.ofReal_le_ofReal ((lpNorm_le_momentNorm κ0 le_rfl (cut N)).trans
      (mul_le_mul_of_nonneg_left (key N (by exact_mod_cast N0)) (by positivity)))
  · filter_upwards [eventually_ge_atTop ⌈M.X w⌉₊] with N h
    exact (min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast h))).symm

/-- Individual finiteness requires no upper bound on the field. -/
theorem _root_.SparseLaw.EdgeLaw.Normalized.moments (H : Normalized d q δ τ a)
    (R : Realizes d a X) (hd : 1 < (d:ℝ)) (hq : 1/√(d:ℝ) < q) (δ0 : 0 ≤ δ) (τ0 : 0 ≤ τ)
    (n : ℕ) : MemLp X (2*n+2 : ℕ) (poisson d) := by
  exact (show Message d q τ from ⟨q, δ, τ, a, X, H, R, hd, hq, le_rfl, δ0, τ0, le_rfl⟩).moments n

/-- All messages are bounded in every L^p, uniformly. -/
theorem uniform (hd : 1 < (d:ℝ)) (hr : 1/√(d:ℝ) < r) : Tame d ⊤ (fun M : Message d r => M.X) (fun _ => 1) := by
  refine .of_momentNorm (fun M => M.real.measurable) (fun p => .of_forall fun M =>
    (M.moments p).mono_exponent (by exact_mod_cast (by omega : p ≤ 2*p+2))) fun n => ?_
  obtain ⟨ρ, h1, h2⟩ := exists_between hr
  obtain ⟨κ, C, κ0, C0, G⟩ := momentNorm_step hd h1 n
  refine ⟨κ, κ0, _, isBigO_const_const (C*2/(r-ρ)) one_ne_zero _, .of_forall fun M => ?_⟩
  have g := G M.real.measurable M.next.real.measurable (M.moments n) M.q0.le M.τ0 M.pos M.next_le
  rw [show momentNorm d κ n M.next.X = momentNorm d κ n M.X from M.momentNorm_next measurable_id κ n, M.unit.eq] at g
  have := mul_le_mul_of_nonneg_right M.qr (momentNorm_nonneg (d := d) (n := n) (y := M.X) κ0)
  rw [le_div_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_left M.τ1 C0]

end Message
end SparseLaw.EdgeLaw
