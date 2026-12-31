module

public import SparseLaw.EdgeLaw.Moments
public import SparseLaw.Tree.Wasserstein
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! Two normalized laws near the edge are equal, and so are their parameters.

Realize both laws by messages X and X' on the same Poisson tree and update them jointly. This changes
neither the laws nor the parameters. Write s = τ + S X, t = τ + S'X for the inputs and Y for the output.
All estimates are for means of squares, with one constant for the moments of s, t and Y (`Moments`).

* The flux J = E[s t Y] ties the parameters together, 1 - q + τ = δ J (`balance`). By Cauchy–Schwarz it
  is bounded below (`flux_low`) and is a Lipschitz function of the message (`flux_sub`). If q or δ is
  common, the gap of the other parameter is therefore a small multiple of the distance (`gap_le`).
* The child sum S divides the squared distance E (X' - X)² by d, since the means agree, and the other
  input enters with the small factor δ. So the joint update contracts the distance (`contraction`).

By iteration the Wasserstein distance of the laws and the gap of the parameters vanish (`unique_near`).
This gives `Normalized.unique_q` and `Normalized.unique_δ`. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.EdgeLaw
open Amplitude PoissonLaw PoissonMoments Stationary Stationary.Tree AmplitudeEdge

variable {d : ℝ≥0} {r : ℝ}

/-- The Cauchy–Schwarz inequality: if x² F + 2 x U + G ≥ 0 for all x, then (E U)² ≤ E F · E G. -/
lemma cauchy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U F G : Ω → ℝ} {m a b : ℝ}
    (hU : Mean μ U m) (hF : Mean μ F a) (hG : Mean μ G b)
    (h : ∀ x : ℝ, ∀ᵐ w ∂μ, 0 ≤ x*x * F w + 2*x * U w + G w) : m^2 ≤ a*b := by
  have := discrim_le_zero (a := a) (b := 2*m) (c := b) fun x => (integral_nonneg_of_ae (h x)).trans_eq
    ((((hF.scale (x*x)).add (hU.scale (2*x))).add hG).eq.trans (by ring))
  rw [discrim] at this
  linarith

/-- One update is Lipschitz in all variables. The path is (s,t) → (s,t') → (s',t'), so a step in t costs
the factor δ' s², which does not involve s'. The part of s'-s keeps its constant, up to the factor 1/l. -/
lemma update_sq {q δ q' δ' s t s' t' l : ℝ} (r0 : 0 < r) (hq : r ≤ q) (hq' : r ≤ q') (δ0 : 0 ≤ δ)
    (δ0' : 0 ≤ δ') (s0 : 0 ≤ s) (t0 : 0 ≤ t) (s0' : 0 ≤ s') (t0' : 0 ≤ t') (l0 : 0 < l) (l1 : l < 1) :
    (update q' δ' (t', s') - update q δ (t, s))^2 ≤ r⁻¹^2*(s'-s)^2/l +
      (r⁻¹*r⁻¹)^2*(3*(δ'^2*(s^4*(t'-t)^2) + (q'-q)^2*s^2 + (δ'-δ)^2*(s^4*t^2)))/(1-l) := by
  have q0 := r0.trans_le hq
  have q0' := r0.trans_le hq'
  have m0 : 0 < 1-l := by linarith
  have inv {x : ℝ} (h : r ≤ x) : 0 ≤ x⁻¹ ∧ x⁻¹ ≤ r⁻¹ := ⟨inv_nonneg.mpr (r0.le.trans h), inv_anti₀ r0 h⟩
  obtain ⟨a0, a⟩ := inv (hq.trans (le_add_of_nonneg_right (by positivity : 0 ≤ δ*t*s)))
  obtain ⟨b0, b⟩ := inv (hq'.trans (le_add_of_nonneg_right (by positivity : 0 ≤ δ'*t'*s)))
  have c : q'/(q'+δ'*t'*s') ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))
  have e : update q' δ' (t', s') - update q δ (t, s) = q'/(q'+δ'*t'*s') * (q'+δ'*t'*s)⁻¹ * (s'-s) -
      (q+δ*t*s)⁻¹ * (q'+δ'*t'*s)⁻¹ * (δ'*(s^2*(t'-t)) + (q'-q)*s + (δ'-δ)*(s^2*t)) := by
    simp only [update]; field_simp; ring
  have split (u v : ℝ) : (u-v)^2 ≤ u^2/l + v^2/(1-l) := by
    rw [div_add_div _ _ l0.ne' m0.ne', le_div_iff₀ (by positivity)]
    linear_combination sq_nonneg ((1-l)*u + l*v)
  have three (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    linarith [sq_nonneg (x-y), sq_nonneg (x-z), sq_nonneg (y-z)]
  have h1 : (q'/(q'+δ'*t'*s') * (q'+δ'*t'*s)⁻¹)^2 ≤ (r⁻¹)^2 :=
    pow_le_pow_left₀ (by positivity) ((mul_le_of_le_one_left b0 c).trans b) 2
  have h2 := pow_le_pow_left₀ (mul_nonneg a0 b0) (mul_le_mul a b b0 (a0.trans a)) 2
  rw [e]
  refine (split _ _).trans (add_le_add ?_ ?_) <;> rw [mul_pow] <;> gcongr
  exact (three _ _ _).trans_eq (by ring)

namespace Message

/-- The constant K bounds the means of all monomials sⁱ tʲ Yᵏ with exponents at most 4, for all messages. -/
def Moments (d : ℝ≥0) (r K : ℝ) : Prop := ∀ (M : Message d r) (i j k : Fin 5), ∃ m ≤ K, Mean (poisson d)
  (fun w => M.input true w ^ (i:ℕ) * M.input false w ^ (j:ℕ) * M.next.X w ^ (k:ℕ)) m

lemma exists_moments (hd : 1 < (d:ℝ)) (hr : 1/√(d:ℝ) < r) : ∃ K : ℝ, 0 < K ∧ Moments d r K := by
  have X := uniform hd hr
  have I (b : Bool) : Tame d ⊤ (fun M : Message d r => M.input b) (fun _ => 1) :=
    (Tame.const (.of_bound 1 (.of_forall fun M => by
      simpa [abs_of_nonneg M.τ0] using M.τ1))).add (X.side (by linarith) b)
  have T (p : Fin 5 × Fin 5 × Fin 5) := (((I true).pow p.1).mul ((I false).pow p.2.1)).mul
    ((X.comp (φ := next) tendsto_top).pow p.2.2)
  simp only [one_pow, mul_one] at T
  choose K _ h using fun p => (T p).integral.exists_pos
  obtain ⟨B, hB⟩ := (Set.finite_range K).bddAbove
  refine ⟨max B 1, by positivity, fun M i j k =>
    ⟨_, (le_abs_self _).trans (?_ : _ ≤ _), eventually_top.mp (T (i,j,k)).integrable M, rfl⟩⟩
  have := eventually_top.mp (h (i,j,k)).bound M
  simp only [norm_one, mul_one, Real.norm_eq_abs] at this
  exact this.trans ((hB ⟨_, rfl⟩).trans (le_max_left _ _))

variable {K : ℝ} (K0 : 0 < K) (H : Moments d r K)

/-! ### The flux -/

/-- The flux J = E[s t Y]. -/
def flux (M : Message d r) : ℝ := ∫ w, M.input true w * M.input false w * M.next.X w ∂poisson d

include H in
lemma flux_mean (M : Message d r) :
    Mean (poisson d) (fun w => M.input true w * M.input false w * M.next.X w) M.flux := by
  obtain ⟨m, _, h⟩ := H M 1 1 1
  simp only [Fin.val_one, pow_one] at h
  exact ⟨h.int, rfl⟩

include H in
/-- The mean of the equation q Y = s - δ s t Y. -/
lemma balance (M : Message d r) : 1 - M.q + M.τ = M.δ * M.flux := by
  have := ((M.next.unit.scale M.q).add ((flux_mean H M).scale M.δ)).eq.symm.trans ((integral_congr_ae
    (M.nonneg.mono fun w ⟨s, t⟩ => ?_)).trans (M.input_mean true).eq)
  · linarith
  · have := M.δ0
    have := M.q0
    simp only [next_eq]; field_simp

include H in
/-- The flux has a lower bound, by (s t)² = (s t Y) (t (q + δ s t)) and the Cauchy–Schwarz inequality. -/
lemma flux_low (M : Message d r) : 0 < M.flux ∧ 1 ≤ M.flux * (M.q + M.δ * K) := by
  obtain ⟨m, hm, t2⟩ := H M 0 2 0
  simp only [Fin.val_zero, Fin.val_two, pow_zero, one_mul, mul_one] at t2
  have δ0 := M.δ0
  have τ0 := M.τ0
  have q0 := M.q0
  have s := M.input_mean true
  have t := M.input_mean false
  have J0 : 0 ≤ M.flux := integral_nonneg_of_ae (by
    filter_upwards [M.nonneg, M.next.pos] with w ⟨s, t⟩ y using mul_nonneg (mul_nonneg s t) y)
  have C := cauchy (s.mul t M.indep) (flux_mean H M) ((t.scale M.q).add ((s.mul t2
    (M.indep.comp measurable_id (measurable_id.pow_const 2))).scale M.δ)) fun x => by
      filter_upwards [M.nonneg] with w ⟨s, t⟩
      have : 0 ≤ M.input false w / (M.q + M.δ*M.input false w*M.input true w) *
        (x*M.input true w + (M.q + M.δ*M.input false w*M.input true w))^2 := by positivity
      refine this.trans_eq ?_
      simp only [next_eq]; field_simp; ring
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ M.δ*(M.τ+1))) J0
  have : (M.τ+1)*(M.τ+1)^3 ≤ (M.τ+1)*(M.flux * (M.q + M.δ*K)) := by linarith
  have := (one_le_pow₀ (by linarith)).trans (le_of_mul_le_mul_left this (by linarith))
  exact ⟨J0.lt_of_ne fun h => by rw [← h] at this; linarith, this⟩

/-- The parameter q is at most 1 + τ ≤ 2, since q Y ≤ s. -/
lemma q_le (M : Message d r) : M.q ≤ 2 := by
  linarith [(M.next.unit.scale M.q).le (M.input_mean true) (M.next_le.mono fun w h => h.2), M.τ1]

/-- If 1 - q + τ is small then δ is small. -/
lemma small_of_balance (hd : 1 < (d:ℝ)) (hr : 1/√(d:ℝ) < r) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : Message d r, 1 - M.q + M.τ ≤ c → M.δ ≤ ε := by
  obtain ⟨K, K0, H⟩ := exists_moments hd hr
  refine ⟨min (1/(2*K)) (ε/4), by positivity, fun M h => ?_⟩
  rw [le_min_iff, le_div_iff₀ (by positivity), balance H M] at h
  obtain ⟨J0, J⟩ := flux_low H M
  have δ0 := M.δ0
  have := mul_le_mul_of_nonneg_left M.q_le (mul_nonneg δ0 J0.le)
  linarith [mul_le_mul_of_nonneg_left J δ0, mul_le_mul_of_nonneg_left h.1 δ0]

/-! ### Two messages -/

/-- The squared distance E (X' - X)². -/
def distance (M M' : Message d r) : ℝ := ∫ w, (M'.X w - M.X w)^2 ∂poisson d

/-- The squared difference of the parameters. -/
def gap (M M' : Message d r) : ℝ := (M'.q-M.q)^2 + (M'.δ-M.δ)^2

lemma memLp_two (M : Message d r) : MemLp M.X 2 (poisson d) := by simpa using M.moments 0

lemma distance_mean (M M' : Message d r) :
    Mean (poisson d) (fun w => (M'.X w - M.X w)^2) (distance M M') :=
  ⟨(M'.memLp_two.sub M.memLp_two).integrable_sq, rfl⟩

lemma distance_nonneg (M M' : Message d r) : 0 ≤ distance M M' := integral_nonneg fun _ => sq_nonneg _

lemma input_sub {M M' : Message d r} (e : M'.τ = M.τ) (b : Bool) (w : Env) :
    M'.input b w - M.input b w = side d b (M'.X - M.X) w := by
  simp only [input, e]
  exact (add_sub_add_left_eq_sub _ _ _).trans (side_sub M'.X M.X w).symm

/-- The inputs differ by child sums of X' - X. As the means agree, the squared distance is divided by d. -/
lemma input_distance {M M' : Message d r} (e : M'.τ = M.τ) (b : Bool) :
    Mean (poisson d) (fun w => (M'.input b w - M.input b w)^2) (distance M M' / d) := by
  have m := M'.real.measurable.sub M.real.measurable
  have h := M'.memLp_two.sub M.memLp_two
  simp only [input_sub e]
  exact ⟨(memLp_side (p := 2) M.dp m h).integrable_sq,
    side_second M.hd m h ((M'.unit.sub M.unit).eq.trans (sub_self 1))⟩

include K0 H in
/-- The flux is a Lipschitz function of the message and its update. -/
lemma flux_sub {M M' : Message d r} (e : M'.τ = M.τ) :
    (M'.flux - M.flux)^2 ≤ 8*K * (distance M M' + distance M.next M'.next) := by
  obtain ⟨m₁, l₁, h₁⟩ := H M' 0 2 2
  obtain ⟨m₂, l₂, h₂⟩ := H M 4 0 0
  obtain ⟨m₃, l₃, h₃⟩ := H M' 0 0 4
  obtain ⟨m₄, l₄, h₄⟩ := H M 2 2 0
  refine (cauchy ((flux_mean H M').sub (flux_mean H M)) (((input_distance e true).add (input_distance e false)).add
    (distance_mean M.next M'.next)) (((h₁.add h₂).add h₃).add h₄) fun x => .of_forall fun w => ?_).trans ?_
  · generalize M.input true w = s, M.input false w = t, M.next.X w = y, M'.input true w = s',
      M'.input false w = t', M'.next.X w = y'
    have : 0 ≤ (x*(s'-s) + t'*y')^2 + (x*(t'-t) + s*y')^2 + (x*(y'-y) + s*t)^2 +
      ((s^2-y'^2)^2 + s^4 + y'^4)/2 := by positivity
    refine this.trans_eq ?_
    simp
    ring
  · have x0 := distance_nonneg M M'
    have y0 := distance_nonneg M.next M'.next
    have xd : distance M M' / d ≤ distance M M' := div_le_self x0 M.hd.le
    calc _ ≤ (distance M M' / d + distance M M' / d + distance M.next M'.next) * (4*K) := by gcongr; linarith
      _ ≤ (2*(distance M M' + distance M.next M'.next)) * (4*K) := by gcongr; linarith
      _ = _ := by ring

include K0 H in
/-- One joint update contracts the distance, up to terms with δ' and with the gap of the parameters. -/
lemma next_sub (hr : 1/√(d:ℝ) < r) : ∃ Λ C : ℝ, 0 ≤ Λ ∧ Λ < 1 ∧ 0 ≤ C ∧ ∀ M M' : Message d r, M'.τ = M.τ →
    distance M.next M'.next ≤ Λ * distance M M' + C * (M'.δ^2 * distance M M' + gap M M') := by
  have r0 : 0 < r := (by positivity : 0 ≤ 1/√(d:ℝ)).trans_lt hr
  obtain ⟨l, h, l1⟩ := exists_between (pow_lt_one₀ (by positivity) ((div_lt_one r0).mpr hr) two_ne_zero)
  have l0 : 0 < l := (by positivity : 0 ≤ (1/√(d:ℝ)/r)^2).trans_lt h
  have m0 := sub_pos.mpr l1
  refine ⟨(1/√(d:ℝ)/r)^2/l, (r⁻¹*r⁻¹)^2*3/(1-l)*K, by positivity, (div_lt_one l0).mpr h, by positivity,
    fun M M' e => ?_⟩
  obtain ⟨m₁, l₁, h₁⟩ := H M 4 0 0
  obtain ⟨m₂, l₂, h₂⟩ := H M 2 0 0
  obtain ⟨m₃, l₃, h₃⟩ := H M 4 2 0
  have T : Mean (poisson d) (fun w => M.input true w ^ 4 * (M'.input false w - M.input false w)^2)
      (m₁ * (distance M M' / d)) := by
    refine Mean.mul (by simpa using h₁) (input_distance e false) ?_
    simp only [input_sub e]
    exact ((vside_side M.real.measurable).indep (M'.real.measurable.sub M.real.measurable)).comp
      ((measurable_const_add M.τ).pow_const 4) (measurable_id.pow_const 2)
  refine ((distance_mean M.next M'.next).le (((input_distance e true).scale (r⁻¹^2/l)).add
    ((((T.scale (M'.δ^2)).add (h₂.scale ((M'.q-M.q)^2))).add (h₃.scale ((M'.δ-M.δ)^2))).scale
      ((r⁻¹*r⁻¹)^2*3/(1-l)))) ?_).trans (add_le_add (le_of_eq ?_) ?_)
  · filter_upwards [M.nonneg, M'.nonneg] with w ⟨s, t⟩ ⟨s', t'⟩
    exact (update_sq r0 M.qr M'.qr M.δ0 M'.δ0 s t s' t' l0 l1).trans_eq (by simp; ring)
  · rw [div_pow, div_pow, Real.sq_sqrt d.coe_nonneg]; field_simp
  · have a := mul_le_mul l₁ (div_le_self (distance_nonneg M M') M.hd.le)
      (div_nonneg (distance_nonneg M M') d.coe_nonneg) K0.le
    rw [mul_assoc _ K, gap]
    gcongr
    linarith [mul_le_mul_of_nonneg_left a (sq_nonneg M'.δ), mul_le_mul_of_nonneg_left l₂ (sq_nonneg (M'.q-M.q)),
      mul_le_mul_of_nonneg_left l₃ (sq_nonneg (M'.δ-M.δ))]

/-! ### Contraction and uniqueness -/

/-- Two messages with the same τ, one more common parameter and small δ. -/
structure Near (ε : ℝ) (M M' : Message d r) : Prop where
  shift : M'.τ = M.τ
  common : M'.q = M.q ∨ M'.δ = M.δ
  left : M.δ ≤ ε
  right : M'.δ ≤ ε

include K0 H in
/-- The gap of the parameters, from the difference (q'-q) + (δ'-δ) J = -δ' (J'-J) of the two balances. -/
lemma gap_le {M M' : Message d r} (N : Near 1 M M') :
    gap M M' ≤ (2+K)^2*(8*K) * (M'.δ^2 * (distance M M' + distance M.next M'.next)) := by
  obtain ⟨J0, J⟩ := flux_low H M
  have J : 1 ≤ ((2+K) * M.flux)^2 := one_le_pow₀ (J.trans (by
    linarith [mul_le_mul_of_nonneg_left (add_le_add M.q_le (mul_le_mul_of_nonneg_right N.left K0.le)) J0.le]))
  have b : ((M'.q-M.q) + (M'.δ-M.δ) * M.flux)^2 = M'.δ^2 * (M'.flux - M.flux)^2 := by
    rw [← mul_pow, ← neg_sq (_ * _)]; congr 1; linarith [balance H M, balance H M', N.shift]
  calc gap M M' ≤ (2+K)^2 * ((M'.q-M.q) + (M'.δ-M.δ) * M.flux)^2 := by
        unfold gap
        rcases N.common with e | e <;> simp only [e, sub_self, zero_mul, zero_add, add_zero, zero_pow two_ne_zero]
        · linarith [mul_le_mul_of_nonneg_left J (sq_nonneg (M'.δ-M.δ))]
        · exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith))
    _ ≤ (2+K)^2 * (M'.δ^2 * (8*K * (distance M M' + distance M.next M'.next))) := by
        rw [b]; gcongr; exact flux_sub K0 H N.shift
    _ = _ := by ring

/-- For small δ a joint update contracts the distance, and the distance bounds the gap of the parameters. -/
theorem contraction (hd : 1 < (d:ℝ)) (hr : 1/√(d:ℝ) < r) : ∃ ε θ : ℝ, 0 < ε ∧ 0 ≤ θ ∧ θ < 1 ∧
    ∀ M M' : Message d r, Near ε M M' →
      distance M.next M'.next ≤ θ * distance M M' ∧ gap M M' ≤ distance M M' := by
  obtain ⟨K, K0, H⟩ := exists_moments hd hr
  obtain ⟨Λ, C, Λ0, Λ1, C0, step⟩ := next_sub K0 H hr
  obtain ⟨A, hA⟩ : ∃ A, A = (2+K)^2*(8*K) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨c, c0, hc⟩ := exists_pos_mul_lt (by linarith : 0 < (1-Λ)/8) ((C+1)*(A+1))
  refine ⟨min c 1, (1+Λ)/2, by positivity, by linarith, by linarith, fun M M' ⟨e, h, h1, h2⟩ => ?_⟩
  rw [le_min_iff] at h1 h2
  have x0 := distance_nonneg M M'
  have y0 := distance_nonneg M.next M'.next
  have st := step M M' e
  have ρ := gap_le K0 H ⟨e, h, h1.2, h2.2⟩
  have δc : M'.δ^2 ≤ c := by linarith [mul_le_mul h2.2 h2.1 M'.δ0 zero_le_one]
  rw [← hA] at ρ
  generalize distance M M' = x, distance M.next M'.next = y, gap M M' = ρ at *
  have P0 : 0 ≤ M'.δ^2*(x+y) := by positivity
  have P := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right δc (add_nonneg x0 y0))
    (by positivity : 0 ≤ (C+1)*(A+1))
  have small := mul_le_mul_of_nonneg_right hc.le (add_nonneg x0 y0)
  have k1 := mul_nonneg A0 P0
  have k2 := mul_nonneg C0 P0
  have k3 := mul_nonneg C0 k1
  have k4 := mul_le_mul_of_nonneg_left ρ C0
  have k5 : 0 ≤ C*(M'.δ^2*y) := by positivity
  have yx : y ≤ x := le_of_mul_le_mul_left (by linarith [mul_nonneg (sub_nonneg.mpr Λ1.le) x0] :
    (1-(1-Λ)/8)*y ≤ (1-(1-Λ)/8)*x) (by linarith)
  have := mul_le_mul_of_nonneg_left yx (by linarith : 0 ≤ 1-Λ)
  have := mul_nonneg Λ0 x0
  constructor <;> linarith

/-- For small δ the law and the parameters are unique. The left side of `key` is the same for all iterates. -/
theorem unique_near (hd : 1 < (d:ℝ)) (hr : 1/√(d:ℝ) < r) : ∃ ε : ℝ, 0 < ε ∧
    ∀ M M' : Message d r, Near ε M M' → M'.a.law = M.a.law ∧ M'.q = M.q ∧ M'.δ = M.δ := by
  obtain ⟨ε, θ, ε0, θ0, θ1, H⟩ := contraction hd hr
  refine ⟨ε, ε0, fun M M' N => ?_⟩
  have key (k : ℕ) : ∀ M M' : Message d r, Near ε M M' →
      wasserstein₂ M'.a.law M.a.law ^ 2 + gap M M' ≤ θ^k * (2 * distance M M') := by
    induction k with
    | zero =>
      intro M M' N
      have W := coupling_bound M'.memLp_two M.memLp_two
      rw [M'.real.map_eq, M.real.map_eq, lpNorm_two (M'.memLp_two.sub M.memLp_two).aestronglyMeasurable,
        Real.le_sqrt (wasserstein_nonneg _ _) (integral_nonneg fun _ => sq_nonneg _)] at W
      change _ ≤ distance M M' at W
      linarith [(H M M' N).2]
    | succ k ih =>
      intro M M' N
      refine (ih M.next M'.next ⟨N.1, N.2, N.3, N.4⟩).trans ?_
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [(H M M' N).1]) (by positivity)
  have lim := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one θ0 θ1).mul_const _) fun k => key k M M' N
  rw [zero_mul, gap] at lim
  have sq (M : Message d r) : Integrable (fun x : ℝ => x^2) M.a.law :=
    ((mean_comp M.real (by fun_prop)).mp ⟨M.memLp_two.integrable_sq, rfl⟩).int
  have W := sq_nonneg (wasserstein₂ M'.a.law M.a.law)
  have q := sq_nonneg (M'.q - M.q)
  have δ := sq_nonneg (M'.δ - M.δ)
  have zero {x : ℝ} (h : x^2 ≤ 0) : x = 0 := pow_eq_zero_iff two_ne_zero |>.mp (h.antisymm (sq_nonneg x))
  exact ⟨eq_of_wasserstein_eq_zero (sq M') (sq M) (zero (by linarith)),
    sub_eq_zero.mp (zero (by linarith)), sub_eq_zero.mp (zero (by linarith))⟩

end Message

/-- A normalized law is the law of a message. -/
lemma Normalized.message {q δ τ : ℝ} {a : RealLaw} (H : Normalized d q δ τ a) (hd : 1 < (d:ℝ))
    (hr : 1/√(d:ℝ) < r) (qr : r ≤ q) (δ0 : 0 ≤ δ) (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1) :
    ∃ M : Message d r, M.a = a ∧ M.q = q ∧ M.δ = δ ∧ M.τ = τ :=
  have ⟨X, R⟩ := exists_on_tree (d := d) (by linarith) a.law
  ⟨⟨q, δ, τ, a, X, H, R, hd, hr, qr, δ0, τ0, τ1⟩, rfl, rfl, rfl, rfl⟩

/-- For q near one and τ ≥ 0 small, including τ = 0, the normalized law and δ are unique. -/
theorem Normalized.unique_q (hd : 1 < (d:ℝ)) : ∃ ε : ℝ, 0 < ε ∧
    ∀ {q δ δ' τ : ℝ} {a a' : RealLaw}, |q-1| ≤ ε → 0 ≤ τ → τ ≤ ε → 0 ≤ δ → 0 ≤ δ' →
      Normalized d q δ τ a → Normalized d q δ' τ a' → a.law = a'.law ∧ δ = δ' := by
  obtain ⟨r, r0, r1, hr⟩ := exists_rate hd
  obtain ⟨ε, ε0, U⟩ := Message.unique_near hd hr
  obtain ⟨c, c0, small⟩ := Message.small_of_balance hd hr ε0
  refine ⟨min (c/2) (1-r), lt_min (by linarith) (by linarith), ?_⟩
  intro q δ δ' τ a a' hq hτ hτε hδ hδ' H H'
  simp only [le_min_iff, abs_le] at hq hτε
  obtain ⟨M, rfl, rfl, rfl, rfl⟩ := H.message hd hr (by linarith) hδ hτ (by linarith)
  obtain ⟨M', rfl, eq, rfl, eτ⟩ := H'.message hd hr (by linarith) hδ' hτ (by linarith)
  obtain ⟨e, -, eδ⟩ := U M M' ⟨eτ, .inl eq, small M (by linarith), small M' (by linarith)⟩
  exact ⟨e.symm, eδ.symm⟩

/-- For δ ≥ 0 and τ ≥ 0 small the normalized law and q are unique among q ≥ r, where r > 1/√d. -/
theorem Normalized.unique_δ (hd : 1 < (d:ℝ)) {r : ℝ} (r0 : 0 < r) (_ : r ≤ 1) (hr : 1 < d*r^2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {q q' δ τ : ℝ} {a a' : RealLaw}, r ≤ q → r ≤ q' → 0 ≤ δ → δ ≤ ε →
      0 ≤ τ → τ ≤ ε → Normalized d q δ τ a → Normalized d q' δ τ a' →
      a.law = a'.law ∧ q = q' := by
  have hr : 1/√(d:ℝ) < r := by
    rw [div_lt_iff₀ (by positivity), ← Real.sqrt_sq r0.le, ← Real.sqrt_mul (by positivity),
      Real.lt_sqrt zero_le_one]
    linarith
  obtain ⟨ε, ε0, U⟩ := Message.unique_near hd hr
  refine ⟨min ε 1, by positivity, ?_⟩
  intro q q' δ τ a a' hq hq' hδ hδε hτ hτε H H'
  rw [le_min_iff] at hδε hτε
  obtain ⟨M, rfl, rfl, rfl, rfl⟩ := H.message hd hr hq hδ hτ hτε.2
  obtain ⟨M', rfl, rfl, eδ, eτ⟩ := H'.message hd hr hq' hδ hτ hτε.2
  obtain ⟨e, eq, -⟩ := U M M' ⟨eτ, .inr eδ, hδε.1, eδ.trans_le hδε.1⟩
  exact ⟨e.symm, eq.symm⟩

end SparseLaw.EdgeLaw
