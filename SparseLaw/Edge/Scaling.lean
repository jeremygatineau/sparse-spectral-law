module

public import SparseLaw.Edge.Family
public import SparseLaw.Tree.Realization
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! The stationary messages enter the edge regime.

Let X = V/(q + U V) be the stationary message at z = (q,η), let m be its mean, and let b = m + η be the
mean of the inputs U and V. We show that X/m is a family of solutions in the sense of `Sol`, with
δ = m² and τ = η/m, and we find the size of these parameters.

1. The contraction in a moment norm bounds all moments of X by the first one (`edgeMessage_tame`), since
   q X ≤ V = η + S X. Here q → 1, but η > 0 is arbitrary.
2. The mean of the equation is η + (1-q) m = J with J = E[V U X]. By step 1, J ≤ K b³. Conversely
   b³ ≤ J (q + K b²), from the tangent line of x ↦ 1/x at q + K b² and from E[U V] = b²
   (`flux_bounds`).
3. So b³ is comparable to η + (1-q) m as long as b is bounded. This is a quadratic inequality for b.
   It gives b² + η/b = O(|1-q| + η^(2/3)) as η → 0 and q → 1 (`edge_scales`), and `stationary_sol`. -/
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped NNReal
noncomputable section
namespace SparseLaw.AmplitudeEdge
open PoissonMoments Stationary Stationary.Tree

variable {d : ℝ≥0}

/-- The joint edge filter q → 1, η ↓ 0. -/
abbrev edge : Filter (ℝ × ℝ) := 𝓝 1 ×ˢ 𝓝[>] 0

/-- The filter q → 1 with an arbitrary η > 0. -/
abbrev strip : Filter (ℝ × ℝ) := 𝓝 1 ×ˢ 𝓟 (Set.Ioi 0)

lemma edge_strip : edge ≤ strip := prod_mono_right _ inf_le_right

lemma strip_pos : ∀ᶠ z : ℝ × ℝ in strip, 0 < z.1 ∧ 0 < z.2 :=
  (tendsto_fst.eventually (lt_mem_nhds zero_lt_one)).and
    (tendsto_snd.eventually (mem_principal_self (Set.Ioi 0)))

lemma edge_pos : ∀ᶠ z : ℝ × ℝ in edge, 0 < z.1 ∧ 0 < z.2 := strip_pos.filter_mono edge_strip

/-- A curve of positive parameters with q → 1 and η → 0 converges along `edge`. -/
lemma tendsto_edge {ι : Type*} {l : Filter ι} {q η : ι → ℝ} (hq : Tendsto q l (𝓝 1))
    (he : Tendsto η l (𝓝 0)) (pos : ∀ᶠ i in l, 0 < η i) : Tendsto (fun i => (q i, η i)) l edge :=
  hq.prodMk (tendsto_nhdsWithin_iff.mpr ⟨he, pos⟩)

/-- Error scale at the edge. -/
def scale (z : ℝ × ℝ) : ℝ := |1 - z.1| + z.2 ^ (2/3 : ℝ)

lemma scale_zero : Tendsto scale edge (𝓝 0) := by
  have a : Tendsto (fun z : ℝ × ℝ => |1 - z.1|) edge (𝓝 0) := by
    simpa using ((tendsto_fst (f := 𝓝 (1:ℝ)) (g := 𝓝[>] (0:ℝ))).const_sub 1).abs
  have b := (tendsto_snd (f := 𝓝 (1:ℝ)) (g := 𝓝[>] (0:ℝ))).mono_right nhdsWithin_le_nhds
    |>.rpow_const (p := (2/3:ℝ)) (.inr (by norm_num))
  unfold scale
  simpa using a.add b

/-! ### The message and its moments -/

/-- The stationary message at z = (q,η), set to zero if a parameter is not positive. -/
def edgeMessage (d : ℝ≥0) (z : ℝ × ℝ) : Env → ℝ := by
  classical exact if 0 < z.1 ∧ 0 < z.2 then stationary d z.1 z.2 else 0

/-- The mean b = m + η of the two inputs at the root. -/
def inputMean (d : ℝ≥0) (z : ℝ × ℝ) : ℝ := mean d z.1 z.2 + z.2

/-- The two inputs η + S X (true) and η + S'X (false) at the root. -/
abbrev edgeInput (d : ℝ≥0) (b : Bool) : ℝ × ℝ → Env → ℝ := arm d b Prod.snd (edgeMessage d)

section pointwise
variable {z : ℝ × ℝ} (h : 0 < z.1 ∧ 0 < z.2)
include h

lemma edgeMessage_of_pos : edgeMessage d z = stationary d z.1 z.2 := by
  unfold edgeMessage; rw [ite_eq_left h]

lemma edgeInput_of_pos (b : Bool) :
    edgeInput d b z = branchInput offspring d z.2 b (stationary d z.1 z.2) := by
  funext w; rw [edgeInput, arm, edgeMessage_of_pos h, branchInput_side]

variable (hd : 0 < (d:ℝ))
include hd

lemma edgeMessage_mean : (∫ w, edgeMessage d z w ∂poisson d) = mean d z.1 z.2 := by
  rw [edgeMessage_of_pos h, stationary_mean hd h.1 h.2]

lemma mean_pos : 0 < mean d z.1 z.2 := by
  rw [← stationary_mean hd h.1 h.2, integral_congr_ae (stationary_eq hd h.1 h.2)]
  exact (inputs_law hd h.1 h.2).mean_pos h.1 h.2

/-- The message lies in [0, 1/η] and solves the equation with δ = 1 and τ = η. -/
lemma edgeMessage_spec : (∀ᵐ w ∂poisson d, 0 ≤ edgeMessage d z w ∧ edgeMessage d z w ≤ 1/z.2) ∧
    Equation d z.1 1 z.2 (edgeMessage d z) := by
  have L := inputs_law hd h.1 h.2
  have e := stationary_eq hd h.1 h.2
  rw [edgeMessage_of_pos h]
  constructor
  · filter_upwards [e, L.nonneg, L.bounded h.1 h.2] with w e a b using e ▸ ⟨a, b⟩
  filter_upwards [e, L.positive h.2] with w e ⟨u, v⟩
  have D : 0 < z.1 + (inputs d z.1 z.2).U w * (inputs d z.1 z.2).V w := by have := h.1; positivity
  have e := (eq_div_iff D.ne').mp e
  simp only [inputs, branchInput_side] at e
  linarith

end pointwise

lemma measurable_edgeMessage (hd : 0 < (d:ℝ)) (z : ℝ × ℝ) : Measurable (edgeMessage d z) := by
  unfold edgeMessage
  split_ifs with h
  · exact (stationary_spec hd h.1 h.2).1
  · exact measurable_const

variable (hd : 1 < (d:ℝ))
include hd

/-- All moments of the message are controlled by b. -/
theorem edgeMessage_tame : Tame d strip (edgeMessage d) (inputMean d) := by
  have dp : 0 < (d:ℝ) := by linarith
  obtain ⟨ρ, ρ0, ρ1, hρ⟩ := exists_rate hd
  have mX := measurable_edgeMessage dp
  have mem (p : ℕ) : ∀ᶠ z in strip, MemLp (edgeMessage d z) p (poisson d) := by
    filter_upwards [strip_pos] with z h
    refine .of_bound (mX z).aestronglyMeasurable (1/z.2) ((edgeMessage_spec h dp).1.mono fun w a => ?_)
    rw [Real.norm_of_nonneg a.1]; exact a.2
  refine .of_momentNorm mX mem fun n => ?_
  obtain ⟨κ, C, κ0, C0, G⟩ := momentNorm_step hd hρ n
  refine ⟨κ, κ0, _, (isBigO_refl (inputMean d) _).const_mul_left (2*C/(1-ρ)), ?_⟩
  filter_upwards [mem (2*n+2), strip_pos,
    tendsto_fst.eventually (lt_mem_nhds (by linarith : (1+ρ)/2 < 1))] with z m h hq
  obtain ⟨b, E⟩ := edgeMessage_spec h dp
  have nn := b.mono fun _ => And.left
  have g := G (mX z) (mX z) m h.1.le h.2.le nn (by
    filter_upwards [nn, E, side_nonneg (b := true) nn, side_nonneg (b := false) nn] with w x e s t
    exact ⟨x, (pointwise h.1 zero_le_one (add_nonneg h.2.le s) (add_nonneg h.2.le t) e).2.2.2.2.2⟩)
  rw [edgeMessage_mean h dp] at g
  have := mul_le_mul_of_nonneg_right hq.le (momentNorm_nonneg κ0 : 0 ≤ momentNorm d κ n (edgeMessage d z))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith), inputMean]
  linarith

/-- All moments of the inputs are controlled by b. -/
lemma edgeInput_tame (b : Bool) : Tame d strip (edgeInput d b) (inputMean d) := by
  refine (Tame.const (.of_bound 1 ?_)).add ((edgeMessage_tame hd).side (by linarith) b)
  filter_upwards [strip_pos] with z h
  have := mean_pos h (d := d) (by linarith)
  rw [one_mul, Real.norm_of_nonneg h.2.le, inputMean, Real.norm_of_nonneg (by linarith [h.2])]
  linarith

/-! ### The cubic flux -/

/-- The mean of the equation is J = η + (1-q) m with J = E[V U X], and J is comparable to b³. -/
theorem flux_bounds : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ z in strip,
    z.2 + (1 - z.1) * mean d z.1 z.2 ≤ K * inputMean d z ^ 3 ∧
    inputMean d z ^ 3 ≤ (z.2 + (1 - z.1) * mean d z.1 z.2) * (z.1 + K * inputMean d z ^ 2) := by
  have dp : 0 < (d:ℝ) := by linarith
  have U := edgeInput_tame hd false
  have V := edgeInput_tame hd true
  have T₁ := V.mul (U.mul (edgeMessage_tame hd))
  have T₂ := (U.mul V).mul ((U.mul V).mul V)
  obtain ⟨C₁, h₁⟩ := T₁.integral.bound
  obtain ⟨C₂, h₂⟩ := T₂.integral.bound
  refine ⟨|C₁| + |C₂|, by positivity, ?_⟩
  filter_upwards [strip_pos, (edgeMessage_tame hd).integrable, T₁.integrable, T₂.integrable, h₁, h₂]
    with z h iX i₁ i₂ h₁ h₂
  have L := inputs_law dp h.1 h.2
  have eL := (integral_congr_ae (stationary_eq dp h.1 h.2)).symm.trans (stationary_mean dp h.1 h.2)
  have m0 := mean_pos h dp
  obtain ⟨nn, E⟩ := edgeMessage_spec h dp
  have nn := nn.mono fun _ => And.left
  have J := E.mean dp (measurable_edgeMessage dp z) iX i₁
  rw [edgeMessage_mean h dp, one_mul] at J
  have b0 : 0 < inputMean d z := add_pos m0 h.2
  have K₁ := le_abs_self C₁
  have K₂ := le_abs_self C₂
  have K₁' := abs_nonneg C₁
  have K₂' := abs_nonneg C₂
  have h₁ := (le_abs_self _).trans h₁
  have h₂ := (le_abs_self _).trans h₂
  rw [show inputMean d z * (inputMean d z * inputMean d z) = inputMean d z ^ 3 by ring,
    Real.norm_of_nonneg (pow_pos b0 3).le] at h₁
  rw [show inputMean d z * inputMean d z * (inputMean d z * inputMean d z * inputMean d z) =
    inputMean d z ^ 5 by ring, Real.norm_of_nonneg (pow_pos b0 5).le] at h₂
  -- the inputs are independent with mean b
  have MU : Mean (poisson d) (edgeInput d false z) (inputMean d z) := by
    have M := (L.moments dp h.1 h.2).one
    rw [edgeInput_of_pos h, inputMean, ← eL]
    exact ⟨L.copies.integrable_iff.mpr M.int, L.copies.integral_eq.trans M.eq⟩
  have MUV : Mean (poisson d) (fun w => edgeInput d false z w * edgeInput d true z w)
      (inputMean d z ^ 2) := by
    have M := L.product dp h.1 h.2
    rw [eL] at M
    rw [edgeInput_of_pos h, edgeInput_of_pos h]
    exact M
  have MJ : Mean (poisson d) _ (z.2 + (1 - z.1) * mean d z.1 z.2) := ⟨i₁, by
    unfold edgeInput arm; linarith⟩
  set b := inputMean d z
  set K := |C₁| + |C₂|
  set j := z.2 + (1 - z.1) * mean d z.1 z.2
  refine ⟨(MJ.eq.symm.trans_le h₁).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), ?_⟩
  -- the tangent line at t
  let t := z.1 + K * b^2
  have q0 := h.1
  have t0 : 0 < t := by positivity
  have tq : z.1 ≤ t := le_add_of_nonneg_right (by positivity)
  have key := (((MUV.scale (2*b)).sub (MU.scale (b^2))).scale (2*t - z.1)).sub (Mean.mk i₂ rfl)
    |>.le (MJ.scale (t^2)) (by
      filter_upwards [E, nn, side_nonneg (b := true) nn, side_nonneg (b := false) nn] with w e x0 v0 u0
      have u0 := add_nonneg h.2.le u0
      have v0 := add_nonneg h.2.le v0
      simp only [edgeInput, arm]
      generalize z.2 + side d true (edgeMessage d z) w = v at *
      generalize z.2 + side d false (edgeMessage d z) w = u at *
      generalize edgeMessage d z w = x at *
      have e : v = x * (z.1 + u*v) := by linarith
      have s₁ : 0 ≤ (2*t - z.1) * (u * (v - b)^2) :=
        mul_nonneg (by linarith) (mul_nonneg u0 (sq_nonneg _))
      have s₂ : 0 ≤ u*v*x*(t - z.1 - u*v)^2 := by positivity
      linear_combination s₁ + s₂ + (u*v*(2*t - z.1 - u*v)) * e)
  have : C₂ * b^5 ≤ K * b^5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine le_of_mul_le_mul_left (?_ : t * b^3 ≤ t * (j * t)) t0
  have : t * b^3 = (2*t - z.1) * (2*b*b^2 - b^2*b) - K*b^5 := by simp only [t]; ring
  linarith

omit hd in
/-- Compare b with η^(1/3). -/
private lemma flux_cases {η b : ℝ} (hη : 0 < η) (hb : 0 < b) :
    η ≤ η^(2/3:ℝ) * b ∨ b^2 ≤ η^(2/3:ℝ) := by
  have E0 : 0 < η^(2/3:ℝ) := Real.rpow_pos_of_pos hη _
  have E3 : (η^(2/3:ℝ))^3 = η^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le, ← Real.rpow_natCast]; norm_num
  refine (le_or_gt η _).imp_right fun h => ?_
  refine le_of_mul_le_mul_left ?_ (pow_pos E0 2)
  calc _ = (η^(2/3:ℝ) * b)^2 := (mul_pow _ _ _).symm
    _ ≤ η^2 := pow_le_pow_left₀ (by positivity) h.le 2
    _ = _ := by rw [← E3]; ring

/-- b² and η/b are of order |1-q| + η^(2/3). -/
theorem edge_scales : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in edge,
    inputMean d z ^ 2 ≤ C * scale z ∧ z.2 ≤ C * scale z * inputMean d z := by
  obtain ⟨K, K0, H⟩ := flux_bounds hd
  have t : Tendsto (fun z => 2*K*scale z) edge (𝓝 0) := by simpa using scale_zero.const_mul (2*K)
  refine ⟨4*K+4, by positivity, ?_⟩
  filter_upwards [H.filter_mono edge_strip, edge_pos, t.eventually (gt_mem_nhds one_pos),
    tendsto_fst.eventually (gt_mem_nhds one_lt_two)] with z ⟨up, lo⟩ h small q2
  have m0 := mean_pos h (d := d) (by linarith)
  have b0 : 0 < inputMean d z := add_pos m0 h.2
  have mb : mean d z.1 z.2 ≤ inputMean d z := le_add_of_nonneg_right h.2.le
  have E0 : 0 < z.2^(2/3:ℝ) := Real.rpow_pos_of_pos h.2 _
  have q0 := h.1
  have s0 : 0 < scale z := by unfold scale; positivity
  have a0 := abs_nonneg (1 - z.1)
  have es : scale z = |1 - z.1| + z.2^(2/3:ℝ) := rfl
  have sq : inputMean d z ^ 2 ≤ 4 * scale z := by
    rcases flux_cases h.2 b0 with c | c
    · -- here the flux is at most scale · b, so b² ≤ scale (q + K b²)
      have J : z.2 + (1 - z.1) * mean d z.1 z.2 ≤ scale z * inputMean d z := by
        have := mul_le_mul (le_abs_self (1 - z.1)) mb m0.le a0
        rw [es]; linarith
      have k : inputMean d z ^ 2 ≤ scale z * (z.1 + K * inputMean d z ^ 2) := by
        refine le_of_mul_le_mul_right ?_ b0
        have := lo.trans (mul_le_mul_of_nonneg_right J (by positivity))
        linarith
      have := mul_le_mul_of_nonneg_right small.le (sq_nonneg (inputMean d z))
      have := mul_le_mul_of_nonneg_left q2.le s0.le
      linarith
    · linarith
  refine ⟨by linarith [mul_nonneg K0 s0.le], ?_⟩
  have h1 : -(1 - z.1) * mean d z.1 z.2 ≤ |1 - z.1| * inputMean d z :=
    mul_le_mul (neg_le_abs _) mb m0.le a0
  have h2 : K * inputMean d z ^ 3 ≤ K * (4 * scale z) * inputMean d z := by
    rw [pow_succ, ← mul_assoc]; gcongr
  have := mul_pos E0 b0
  have := mul_pos s0 b0
  rw [es] at *
  linarith

/-- The order of δ = m² and τ = η/m. -/
theorem sizes : (fun z : ℝ × ℝ => mean d z.1 z.2 ^ 2) =O[edge] scale ∧
    (fun z : ℝ × ℝ => z.2 / mean d z.1 z.2) =O[edge] scale ∧
    ∀ᶠ z in edge, inputMean d z ≤ 2 * mean d z.1 z.2 := by
  obtain ⟨C, C0, H⟩ := edge_scales hd
  have half : ∀ᶠ z in edge, inputMean d z ≤ 2 * mean d z.1 z.2 := by
    have s0 : Tendsto (fun z => C * scale z) edge (𝓝 0) := by simpa using scale_zero.const_mul C
    filter_upwards [H, edge_pos, s0.eventually (gt_mem_nhds one_half_pos)] with z ⟨_, b⟩ h small
    have m0 := mean_pos h (d := d) (by linarith)
    have := mul_le_mul_of_nonneg_right small.le (add_pos m0 h.2).le
    unfold inputMean at *
    linarith
  refine ⟨.of_bound C ?_, .of_bound (2*C) ?_, half⟩ <;>
    filter_upwards [H, half, edge_pos] with z ⟨a, b⟩ c h <;>
    have m0 := mean_pos h (d := d) (by linarith) <;>
    have s : 0 ≤ scale z := by have := h.2; unfold scale; positivity
  · rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg s]
    exact (pow_le_pow_left₀ m0.le (le_add_of_nonneg_right h.2.le) 2).trans a
  · rw [Real.norm_of_nonneg (div_nonneg h.2.le m0.le), Real.norm_of_nonneg s, div_le_iff₀ m0]
    have := mul_le_mul_of_nonneg_left c (mul_nonneg C0 s)
    linarith

/-- For q ≤ 1 the shift η/m is of order η^(2/3) alone, uniformly in q. -/
lemma shift_rate : ∃ C : ℝ, ∀ᶠ z in edge, z.1 ≤ 1 →
    z.2 / mean d z.1 z.2 ≤ C * z.2^(2/3:ℝ) := by
  obtain ⟨K, K0, H⟩ := flux_bounds hd
  refine ⟨2*K+2, ?_⟩
  filter_upwards [H.filter_mono edge_strip, (sizes hd).2.2, edge_pos] with z ⟨up, _⟩ half h q1
  have m0 := mean_pos h (d := d) (by linarith)
  have b0 : 0 < inputMean d z := add_pos m0 h.2
  have E0 : 0 < z.2^(2/3:ℝ) := Real.rpow_pos_of_pos h.2 _
  have key : z.2 ≤ (K+1) * z.2^(2/3:ℝ) * inputMean d z := by
    have := mul_pos E0 b0
    rcases flux_cases h.2 b0 with c | c
    · linarith [mul_nonneg K0 this.le]
    · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c K0) b0.le
      have := mul_nonneg (sub_nonneg.mpr q1) m0.le
      linarith
  rw [div_le_iff₀ m0]
  refine key.trans ((mul_le_mul_of_nonneg_left half (by positivity)).trans_eq (by ring))

/-! ### The normalized family -/

omit hd in
/-- The equation for X, normalized by a number m. -/
lemma Equation.rescale {q η m : ℝ} {X : Env → ℝ} (hm : m ≠ 0) (E : Equation d q 1 η X) :
    Equation d q (m^2) (η/m) (fun w => X w / m) := by
  filter_upwards [E] with w e
  simp only [div_eq_inv_mul, side_mul]
  field_simp
  linear_combination e

/-- The normalized message X/m. -/
def amp (d : ℝ≥0) (z : ℝ × ℝ) (w : Env) : ℝ := edgeMessage d z w / mean d z.1 z.2

omit hd in
lemma amp_of_pos {z : ℝ × ℝ} (h : 0 < z.1 ∧ 0 < z.2) :
    amp d z = fun w => stationary d z.1 z.2 w / mean d z.1 z.2 := by
  funext w; rw [amp, edgeMessage_of_pos h]

omit hd in
/-- The arms of X/m are the inputs divided by m. -/
lemma arm_amp {z : ℝ × ℝ} (h : 0 < z.1 ∧ 0 < z.2) (b : Bool) (w : Env) :
    arm d b (fun z => z.2 / mean d z.1 z.2) (amp d) z w =
      branchInput offspring d z.2 b (stationary d z.1 z.2) w / mean d z.1 z.2 := by
  rw [arm, amp_of_pos h]
  simp only [branchInput_side, div_eq_inv_mul, side_mul, mul_add]

omit hd in
lemma measurable_amp (hd : 0 < (d:ℝ)) (z : ℝ × ℝ) : Measurable (amp d z) :=
  (measurable_edgeMessage hd z).div_const _

lemma amp_tame : Tame d edge (amp d) (fun _ => 1) := by
  have T := ((edgeMessage_tame hd).mono_filter edge_strip).mul
    (Tame.const (isBigO_refl (fun z : ℝ × ℝ => (mean d z.1 z.2)⁻¹) edge))
  refine T.weight (.of_bound 2 ?_)
  filter_upwards [(sizes hd).2.2, edge_pos] with z b h
  have m0 := mean_pos h (d := d) (by linarith)
  have b0 : 0 < inputMean d z := add_pos m0 h.2
  rw [norm_one, mul_one, Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_iff₀ m0]
  exact b

/-- The normalized stationary messages form a solution family. -/
theorem stationary_sol : Sol d edge (fun z => z.1)
    (fun z => mean d z.1 z.2 ^ 2) (fun z => z.2 / mean d z.1 z.2) (amp d) := by
  have dp : 0 < (d:ℝ) := by linarith
  obtain ⟨δO, τO, -⟩ := sizes hd
  refine ⟨amp_tame hd, ?_, ?_, tendsto_fst, δO.trans_tendsto scale_zero, τO.trans_tendsto scale_zero,
    .of_forall fun _ => sq_nonneg _, ?_, ?_⟩ <;> filter_upwards [edge_pos] with z h <;>
    have m0 := mean_pos h dp
  · exact (edgeMessage_spec h dp).1.mono fun w a => div_nonneg a.1 m0.le
  · unfold amp
    rw [integral_div, edgeMessage_mean h dp, div_self m0.ne']
  · exact div_nonneg h.2.le m0.le
  · exact (edgeMessage_spec h dp).2.rescale m0.ne'

/-- The parameters of this family are at distance O(|1-q| + η^(2/3)) from the edge. -/
lemma defect_scale : defect (fun z => z.1) (fun z => mean d z.1 z.2 ^ 2)
    (fun z => z.2 / mean d z.1 z.2) =O[edge] scale := by
  obtain ⟨δO, τO, -⟩ := sizes hd
  refine (IsBigO.add (.of_bound 1 ?_) δO.abs_left).add τO.abs_left
  filter_upwards [edge_pos] with z h
  have := Real.rpow_nonneg h.2.le (2/3 : ℝ)
  rw [one_mul, norm_abs_eq_norm, Real.norm_eq_abs]
  exact (le_add_of_nonneg_right this).trans (le_abs_self _)

/-- 1 - F_η(q) as the polynomial observable δ E[t Y]. -/
theorem regularized_eq : ∀ᶠ z in edge, 1 - regularized d z.1 z.2 =
    mean d z.1 z.2 ^ 2 * ∫ w, arm d false (fun z => z.2 / mean d z.1 z.2) (amp d) z w * amp d z w
      ∂poisson d := by
  have dp : 0 < (d:ℝ) := by linarith
  filter_upwards [edge_pos] with z h
  have m0 := (mean_pos h dp).ne'
  rw [← (realization dp).regularized_eq dp h.1 h.2, Family.regularized, sub_sub_cancel,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [stationary_eq dp h.1 h.2] with w e
  rw [arm_amp h, amp_of_pos h]
  simp only [e, realization, inputs, Inputs.R, Inputs.X]
  field_simp

end SparseLaw.AmplitudeEdge
