module

public import SparseLaw.Tree.MomentNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! The linearized message equation contracts in a moment norm.

The difference of two normalized messages satisfies an equation Z' = a S Z + b S'Z + r g + f, where Z
and Z' are centred, S and S' are the two child sums and r is an unknown scalar. By `Admissible`,
|a| ≤ A < √d and a is close to a constant α, b is small and dominated by a function β of the V-side,
and E g stays away from zero.

* E S Z = 0, so α drops out of the mean of the equation. This gives
  |r| |E g| ≤ (‖a - α‖₂ + ‖β‖₂) ‖Z‖₂ + ‖f‖₂ (`scalar_bound`), and r is small compared with Z.
* In a moment norm, a S Z costs a factor A ρ < 1. As β and S'Z are independent, b S'Z costs only the
  norm of β (`momentNorm_vside`).

Hence N(Z') ≤ θ N(Z) + C N(f) with θ < 1, uniformly over Z, Z' and f (`linear_step`). Iteration gives
the dynamic estimate. The case Z' = Z is the stationary one (`Admissible.solve`): Z and r are of the
order of f. Stability, uniqueness and smoothness in the edge regime all come from it. -/
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Finset
open scoped NNReal
noncomputable section
namespace SparseLaw.AmplitudeEdge
open PoissonMoments Stationary Stationary.Tree

variable {ι κ : Type*} {l : Filter ι} {d : ℝ≥0}

/-- The hypotheses on the coefficients of Z' = a S Z + b S'Z + r g + f. -/
structure Admissible (d : ℝ≥0) (l : Filter ι) (a b g : ι → Env → ℝ) : Prop where
  ma : ∀ i, Measurable (a i)
  mb : ∀ i, Measurable (b i)
  bound : ∃ A : ℝ, 0 ≤ A ∧ A / √(d:ℝ) < 1 ∧ ∀ᶠ i in l, ∀ᵐ w ∂poisson d, |a i w| ≤ A
  near : ∃ α : ι → ℝ, Tendsto (fun i => lpNorm (fun w => a i w - α i) 2 (poisson d)) l (𝓝 0)
  small : ∃ β : ι → Env → ℝ, (∀ i, VSide (β i)) ∧ (∀ p : ℕ, ∀ᶠ i in l, MemLp (β i) p (poisson d)) ∧
    (∀ p : ℕ, Tendsto (fun i => lpNorm (β i) p (poisson d)) l (𝓝 0)) ∧
    ∀ᶠ i in l, ∀ᵐ w ∂poisson d, |b i w| ≤ |β i w|
  tame : Tame d l g (fun _ => 1)
  mean : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, c ≤ |∫ w, g i w ∂poisson d|

/-- Restriction to a finer filter or a subfamily. -/
lemma Admissible.comp {a b g : ι → Env → ℝ} (h : Admissible d l a b g) {l' : Filter κ} {φ : κ → ι}
    (k : Tendsto φ l' l) :
    Admissible d l' (fun j => a (φ j)) (fun j => b (φ j)) (fun j => g (φ j)) := by
  obtain ⟨A, A0, Ad, hA⟩ := h.bound
  obtain ⟨α, hα⟩ := h.near
  obtain ⟨β, b1, b2, b3, b4⟩ := h.small
  obtain ⟨c, c0, hc⟩ := h.mean
  exact ⟨fun _ => h.ma _, fun _ => h.mb _, ⟨A, A0, Ad, k.eventually hA⟩, ⟨_, hα.comp k⟩,
    ⟨_, fun _ => b1 _, fun p => k.eventually (b2 p), fun p => (b3 p).comp k, k.eventually b4⟩,
    h.tame.comp k, ⟨c, c0, k.eventually hc⟩⟩

/-- The unknown part of a linear system. No integrability rate is assumed. -/
structure Solves (d : ℝ≥0) (l : Filter ι) (a b g f Z : ι → Env → ℝ) (r : ι → ℝ) : Prop where
  meas : ∀ i, Measurable (Z i)
  mem : ∀ p : ℕ, ∀ᶠ i in l, MemLp (Z i) p (poisson d)
  centered : ∀ᶠ i in l, (∫ w, Z i w ∂poisson d) = 0
  eq : ∀ᶠ i in l, ∀ᵐ w ∂poisson d, Z i w =
    a i w * side d true (Z i) w + b i w * side d false (Z i) w + r i * g i w + f i w

section one
variable {a b g f Z Z' β : Env → ℝ} {α r : ℝ}

/-- The moment norm of a product b S'Z, where b is dominated by a function β of the other side. -/
lemma momentNorm_vside {κ : ℝ} (κ0 : 0 < κ) {n : ℕ} (V : VSide β) (mb : Measurable b)
    (hb : ∀ᵐ v ∂poisson d, |b v| ≤ |β v|) (hβ : MemLp β (2*n+2 : ℕ) (poisson d))
    (mZ : Measurable Z) (hZ : MemLp (side d false Z) (2*n+2 : ℕ) (poisson d)) :
    MemLp (fun v => b v * side d false Z v) (2*n+2 : ℕ) (poisson d) ∧
    momentNorm d κ n (fun v => b v * side d false Z v) ≤
      (∑ j ∈ range (n+1), lpNorm β (2*j+2 : ℕ) (poisson d)) * momentNorm d κ n (side d false Z) := by
  have key (j : ℕ) (hj : j ≤ n) : MemLp (fun v => b v * side d false Z v) (2*j+2 : ℕ) (poisson d) ∧
      lpNorm (fun v => b v * side d false Z v) (2*j+2 : ℕ) (poisson d) ≤
        lpNorm β (2*j+2 : ℕ) (poisson d) * lpNorm (side d false Z) (2*j+2 : ℕ) (poisson d) := by
    have le : ((2*j+2 : ℕ) : ENNReal) ≤ (2*n+2 : ℕ) := by exact_mod_cast (by omega : 2*j+2 ≤ 2*n+2)
    have m := lpNorm_vside_mul V mZ (by omega) (hβ.mono_exponent le) (hZ.mono_exponent le)
    rw [← m.2]
    refine lpNorm_mono_ae' m.1 (mb.mul (measurable_side mZ)) (hb.mono fun v hv => ?_)
    simp only [abs_mul]; exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  refine ⟨(key n le_rfl).1, ?_⟩
  unfold momentNorm
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have e := single_le_sum (f := fun j => lpNorm β (2*j+2 : ℕ) (poisson d))
    (fun _ _ => lpNorm_nonneg) hj
  calc κ^j * lpNorm (fun v => b v * side d false Z v) (2*j+2 : ℕ) (poisson d)
      ≤ κ^j * (lpNorm β (2*j+2 : ℕ) (poisson d) *
          lpNorm (side d false Z) (2*j+2 : ℕ) (poisson d)) :=
        mul_le_mul_of_nonneg_left (key j (Nat.lt_succ_iff.mp (mem_range.mp hj))).2 (by positivity)
    _ ≤ κ^j * ((∑ j ∈ range (n+1), lpNorm β (2*j+2 : ℕ) (poisson d)) *
          lpNorm (side d false Z) (2*j+2 : ℕ) (poisson d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e lpNorm_nonneg) (by positivity)
    _ = _ := by ring

/-- The scalar r of a linear step, from the mean of the equation. -/
lemma scalar_bound_one (hd : 1 < (d:ℝ)) (ha : MemLp (fun v => a v - α) (2:ℕ) (poisson d))
    (mb : Measurable b) (hb : ∀ᵐ v ∂poisson d, |b v| ≤ |β v|) (hβ : MemLp β (2:ℕ) (poisson d))
    (mZ : Measurable Z) (hZ : MemLp Z (2:ℕ) (poisson d)) (zZ : (∫ v, Z v ∂poisson d) = 0)
    (zZ' : (∫ v, Z' v ∂poisson d) = 0) (hg : Integrable g (poisson d))
    (hf : MemLp f (1:ℕ) (poisson d)) (eq : ∀ᵐ v ∂poisson d,
      Z' v = a v * side d true Z v + b v * side d false Z v + r * g v + f v) :
    |r| * |∫ v, g v ∂poisson d| ≤ (lpNorm (fun v => a v - α) (2:ℕ) (poisson d) +
      lpNorm β (2:ℕ) (poisson d)) * lpNorm Z (2:ℕ) (poisson d) + lpNorm f (1:ℕ) (poisson d) := by
  have dp : 0 < (d:ℝ) := by linarith
  have int {u : Env → ℝ} (h : MemLp u (2:ℕ) (poisson d)) : Integrable u (poisson d) :=
    h.integrable (by norm_num)
  -- Cauchy–Schwarz against a child sum
  have cs (s : Bool) {u : Env → ℝ} (hu : MemLp u (2:ℕ) (poisson d)) :
      Integrable (fun v => u v * side d s Z v) (poisson d) ∧
      |∫ v, u v * side d s Z v ∂poisson d| ≤
        lpNorm u (2:ℕ) (poisson d) * lpNorm Z (2:ℕ) (poisson d) := by
    have half : lpNorm (side d s Z) (2:ℕ) (poisson d) ≤ lpNorm Z (2:ℕ) (poisson d) := by
      have := lpNorm_side_two (b := s) hd mZ (by exact_mod_cast hZ) zZ
      push_cast
      rw [this]
      exact mul_le_of_le_one_left lpNorm_nonneg
        ((div_le_one (by positivity)).mpr (Real.one_le_sqrt.mpr hd.le))
    obtain ⟨m, e⟩ := lpNorm_mul_le (p := 1) (by simpa using hu)
      (by simpa using memLp_side (b := s) dp mZ hZ)
    refine ⟨memLp_one_iff_integrable.mp (by simpa using m), ?_⟩
    refine (by simpa using abs_moment_le m le_rfl : _ ≤ _).trans (e.trans ?_)
    exact mul_le_mul_of_nonneg_left half lpNorm_nonneg
  obtain ⟨mb2, nb⟩ := lpNorm_mono_ae' hβ mb hb
  obtain ⟨i1, e1⟩ := cs true ha
  obtain ⟨i2, e2⟩ := cs false mb2
  have S0 : Mean (poisson d) (side d true Z) 0 :=
    ⟨integrable_side dp mZ (int hZ), (integral_side dp mZ (int hZ)).trans zZ⟩
  have T := ((((Mean.mk i1 rfl).add (S0.scale α)).add (Mean.mk i2 rfl)).add
    ((Mean.mk hg rfl).scale r)).add (Mean.mk (hf.integrable (by simp)) rfl)
  have zero := T.eq.symm.trans ((integral_congr_ae (eq.mono fun v h => by
    rw [h]; ring : _ =ᵐ[poisson d] Z')).trans zZ')
  have e3 : |∫ v, f v ∂poisson d| ≤ lpNorm f (1:ℕ) (poisson d) := by
    simpa using abs_moment_le hf le_rfl
  have key : r * (∫ v, g v ∂poisson d) = -((∫ v, (a v - α) * side d true Z v ∂poisson d) +
      (∫ v, b v * side d false Z v ∂poisson d) + ∫ v, f v ∂poisson d) := by linarith
  rw [← abs_mul, key, abs_neg, add_mul]
  refine (abs_add_three _ _ _).trans (add_le_add (add_le_add e1 (e2.trans ?_)) e3)
  exact mul_le_mul_of_nonneg_right nb lpNorm_nonneg

/-- The scalar r of a linear step, from the mean of the equation. -/
lemma scalar_bound (hd : 1 < (d:ℝ)) (ha : MemLp (fun v => a v - α) (2:ℕ) (poisson d))
    (mb : Measurable b) (hb : ∀ᵐ v ∂poisson d, |b v| ≤ |β v|) (hβ : MemLp β (2:ℕ) (poisson d))
    (mZ : Measurable Z) (hZ : MemLp Z (2:ℕ) (poisson d)) (zZ : (∫ v, Z v ∂poisson d) = 0)
    (zZ' : (∫ v, Z' v ∂poisson d) = 0) (hg : Integrable g (poisson d))
    (hf : MemLp f (2:ℕ) (poisson d)) (eq : ∀ᵐ v ∂poisson d,
      Z' v = a v * side d true Z v + b v * side d false Z v + r * g v + f v) :
    |r| * |∫ v, g v ∂poisson d| ≤ (lpNorm (fun v => a v - α) (2:ℕ) (poisson d) +
      lpNorm β (2:ℕ) (poisson d)) * lpNorm Z (2:ℕ) (poisson d) + lpNorm f (2:ℕ) (poisson d) := by
  have h : (1:ℕ) ≤ 2 := one_le_two
  exact (scalar_bound_one hd ha mb hb hβ mZ hZ zZ zZ' hg
    (hf.mono_exponent (by norm_num)) eq).trans (add_le_add le_rfl (lpNorm_mono_nat h hf))

/-- The estimate before absorption, with an arbitrary independent majorant for the second
multiplier. Take the smallest c satisfying d ≤ (cd)^(k+2) for the sharp leading constant. -/
theorem linear_lp (hd : 1 < (d:ℝ)) {k : ℕ} (hk : Even k) {c : ℝ} (c0 : 0 ≤ c)
    (hc : (d:ℝ) ≤ (c*d)^(k+2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Z Z' a b β g f : Env → ℝ} {A r : ℝ},
      Measurable Z → MemLp Z (k+2 : ℕ) (poisson d) → (∫ v, Z v ∂poisson d) = 0 →
      Measurable a → Measurable b → Measurable β →
      (∀ᵐ v ∂poisson d, |a v| ≤ A) → (∀ᵐ v ∂poisson d, |b v| ≤ |β v|) →
      IndepFun β (side d false Z) (poisson d) →
      MemLp β (k+2 : ℕ) (poisson d) → MemLp g (k+2 : ℕ) (poisson d) →
      (∀ᵐ v ∂poisson d, Z' v = a v * side d true Z v + b v * side d false Z v + r * g v + f v) →
      lpNorm Z' (k+2 : ℕ) (poisson d) ≤ (|A| + lpNorm β (k+2 : ℕ) (poisson d)) *
        (c * lpNorm Z (k+2 : ℕ) (poisson d) + C * lpNorm Z k (poisson d)) +
        |r| * lpNorm g (k+2 : ℕ) (poisson d) + lpNorm f (k+2 : ℕ) (poisson d) := by
  have dp : 0 < (d:ℝ) := by linarith
  obtain ⟨C, C0, G⟩ := side_sharp dp hk c0 hc
  refine ⟨C, C0, fun {Z Z' a b β g f A r} mZ hZ zZ ma mb mβ ha hb ind hβ hg eq => ?_⟩
  have S := memLp_side (b := true) dp mZ hZ
  have B := lpNorm_mul_indep (by omega) mβ (measurable_side mZ) ind hβ
    (memLp_side dp mZ hZ)
  have D := lpNorm_mono_ae' (f := fun v => a v * side d true Z v) (S.const_mul A) (ma.mul (measurable_side mZ))
    (ha.mono fun v h => by
      rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (h.trans (le_abs_self _)) (abs_nonneg _))
  have E := lpNorm_mono_ae' (f := fun v => b v * side d false Z v) B.1 (mb.mul (measurable_side mZ)) (hb.mono fun v h => by
    rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _))
  have hp : (1:ENNReal) ≤ (k+2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ k+2)
  have scale (s : ℝ) (x : Env → ℝ) : lpNorm (fun v => s*x v) (k+2 : ℕ) (poisson d) =
      |s| * lpNorm x (k+2 : ℕ) (poisson d) := by
    change lpNorm (s • x) _ _ = _
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs]
  rw [show lpNorm Z' (k+2 : ℕ) (poisson d) = _ from
    congrArg ENNReal.toReal (eLpNorm_congr_ae eq), add_mul, ← scale r]
  refine (lpNorm_add_le ((D.1.add E.1).add (hg.const_mul r)) hp).trans (add_le_add_left ?_ _)
  refine (lpNorm_add_le (D.1.add E.1) hp).trans (add_le_add_left ?_ _)
  refine (lpNorm_add_le D.1 hp).trans (add_le_add (D.2.trans ?_) (E.2.trans ?_))
  · rw [scale]; exact mul_le_mul_of_nonneg_left (G true mZ hZ zZ) (abs_nonneg _)
  · rw [B.2]; exact mul_le_mul_of_nonneg_left (G false mZ hZ zZ) lpNorm_nonneg

end one

/-- One step of the linearized equation contracts, uniformly over all centred Z, Z' and all
forcings f. The scalar is bounded by the same data. -/
theorem linear_step (hd : 1 < (d:ℝ)) {a b g : ι → Env → ℝ}
    (H : Admissible d l a b g) (n : ℕ) :
    ∃ κ θ C : ℝ, 0 < κ ∧ 0 ≤ θ ∧ θ < 1 ∧ 0 ≤ C ∧ ∀ᶠ i in l, ∀ {Z Z' f : Env → ℝ} {r : ℝ},
      Measurable Z → MemLp Z (2*n+2 : ℕ) (poisson d) → (∫ v, Z v ∂poisson d) = 0 →
      (∫ v, Z' v ∂poisson d) = 0 → MemLp f (2*n+2 : ℕ) (poisson d) →
      (∀ᵐ v ∂poisson d,
        Z' v = a i v * side d true Z v + b i v * side d false Z v + r * g i v + f v) →
      momentNorm d κ n Z' ≤ θ * momentNorm d κ n Z + C * momentNorm d κ n f ∧
        |r| ≤ C * (momentNorm d κ n Z + momentNorm d κ n f) := by
  have dp : 0 < (d:ℝ) := by linarith
  obtain ⟨A, A0, Ad, hA⟩ := H.bound
  obtain ⟨α, hα⟩ := H.near
  obtain ⟨β, hV, mβ, tβ, hβ⟩ := H.small
  obtain ⟨c, c0, hc⟩ := H.mean
  -- a rate ρ > d^(-1/2) with A ρ < 1
  obtain ⟨ρ, h1, h2⟩ : ∃ ρ, 1/√(d:ℝ) < ρ ∧ A*ρ < 1 := by
    have lim : Tendsto (fun ρ => A*ρ) (𝓝[>] (1/√(d:ℝ))) (𝓝 (A*(1/√(d:ℝ)))) :=
      ((continuous_const_mul A).tendsto _).mono_left nhdsWithin_le_nhds
    have above : ∀ᶠ ρ in 𝓝[>] (1/√(d:ℝ)), 1/√(d:ℝ) < ρ := self_mem_nhdsWithin
    exact (above.and (lim.eventually_lt_const (by rwa [mul_one_div]))).exists
  have ρ0 : 0 < ρ := (by positivity : 0 ≤ 1/√(d:ℝ)).trans_lt h1
  obtain ⟨κ, κ0, G⟩ := exists_momentNorm hd h1 n
  obtain ⟨K, hK⟩ := (H.tame.momentNorm κ n).bound
  let e := fun i => lpNorm (fun v => a i v - α i) (2:ℕ) (poisson d) + lpNorm (β i) (2:ℕ) (poisson d)
  let B := fun i => ∑ j ∈ range (n+1), lpNorm (β i) (2*j+2 : ℕ) (poisson d)
  have te : Tendsto e l (𝓝 0) := by simpa [e] using hα.add (tβ 2)
  have tB : Tendsto B l (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum (range (n+1)) fun j _ => tβ (2*j+2)
  have t : Tendsto (fun i => B i * ρ + e i / c * |K|) l (𝓝 0) := by
    simpa using (tB.mul_const ρ).add ((te.div_const c).mul_const |K|)
  refine ⟨κ, (1+A*ρ)/2, |K|/c + 1/c + 1, κ0, by positivity, by linarith, by positivity, ?_⟩
  filter_upwards [hA, hβ, mβ (2*n+2), H.tame.mem (2*n+2), hK, hc,
    t.eventually (gt_mem_nhds (by linarith : 0 < (1-A*ρ)/2)), te.eventually (gt_mem_nhds one_pos)]
    with i hA hβ mβ mg hK hc small e1 Z Z' f r mZ hZ zZ zZ' hf eq
  have two {u : Env → ℝ} (h : MemLp u (2*n+2 : ℕ) (poisson d)) : MemLp u (2:ℕ) (poisson d) :=
    h.mono_exponent (by exact_mod_cast (by omega : 2 ≤ 2*n+2))
  have N0 := momentNorm_nonneg (d := d) (n := n) (y := Z) κ0
  have F0 := momentNorm_nonneg (d := d) (n := n) (y := f) κ0
  have g0 := momentNorm_nonneg (d := d) (n := n) (y := g i) κ0
  rw [norm_one, _root_.mul_one, Real.norm_of_nonneg g0] at hK
  -- the scalar
  have ma : MemLp (a i) (2:ℕ) (poisson d) := (memLp_const A).mono (H.ma i).aestronglyMeasurable
    (hA.mono fun v hv => by simpa [abs_of_nonneg A0] using hv)
  have R : |r| ≤ (e i * momentNorm d κ n Z + momentNorm d κ n f) / c := by
    rw [le_div_iff₀ c0]
    refine (mul_le_mul_of_nonneg_left hc (abs_nonneg r)).trans ((scalar_bound hd
      (ma.sub (memLp_const (α i))) (H.mb i) hβ (two mβ) mZ (two hZ) zZ zZ'
      (mg.integrable (by exact_mod_cast (by omega : 1 ≤ 2*n+2))) (two hf) eq).trans ?_)
    exact add_le_add (mul_le_mul_of_nonneg_left (two_le_momentNorm κ0)
      (add_nonneg lpNorm_nonneg lpNorm_nonneg)) (two_le_momentNorm κ0)
  -- the four terms in the moment norm
  have S1 := memLp_side (b := true) dp mZ hZ
  have dom : ∀ᵐ v ∂poisson d, |a i v * side d true Z v| ≤ |A * side d true Z v| :=
    hA.mono fun v h => by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (h.trans (le_abs_self _)) (abs_nonneg _)
  have maS : Measurable (fun v => a i v * side d true Z v) := (H.ma i).mul (measurable_side mZ)
  have M1 := (lpNorm_mono_ae' (S1.const_mul A) maS dom).1
  have E1 := momentNorm_mono κ0 maS (S1.const_mul A) dom
  rw [momentNorm_smul, abs_of_nonneg A0] at E1
  have E1 := E1.trans (mul_le_mul_of_nonneg_left (G true mZ hZ zZ) A0)
  obtain ⟨M2, E2⟩ := momentNorm_vside κ0 (hV i) (H.mb i) hβ mβ mZ (memLp_side (b := false) dp mZ hZ)
  have E2 := E2.trans (mul_le_mul_of_nonneg_left (G false mZ hZ zZ)
    (sum_nonneg fun _ _ => lpNorm_nonneg))
  have T : momentNorm d κ n Z' ≤ momentNorm d κ n (fun v => a i v * side d true Z v) +
      momentNorm d κ n (fun v => b i v * side d false Z v) + |r| * momentNorm d κ n (g i) +
        momentNorm d κ n f := by
    rw [← momentNorm_smul, momentNorm_congr eq]
    refine (momentNorm_add κ0 ((M1.add M2).add (mg.const_mul r))).trans (add_le_add_left ?_ _)
    exact (momentNorm_add κ0 (M1.add M2)).trans (add_le_add_left (momentNorm_add κ0 M1) _)
  have R2 := mul_le_mul R (hK.trans (le_abs_self K)) g0 ((abs_nonneg _).trans R)
  constructor
  · have sm := mul_le_mul_of_nonneg_right small.le N0
    have x : 0 ≤ 1/c * momentNorm d κ n f := by positivity
    calc momentNorm d κ n Z' ≤ A * (ρ * momentNorm d κ n Z) + B i * (ρ * momentNorm d κ n Z) +
          (e i * momentNorm d κ n Z + momentNorm d κ n f) / c * |K| + momentNorm d κ n f := by linarith
      _ = A*ρ * momentNorm d κ n Z + (B i * ρ + e i / c * |K|) * momentNorm d κ n Z +
          (|K|/c + 1) * momentNorm d κ n f := by ring
      _ ≤ _ := by linarith
  · have x := mul_le_mul_of_nonneg_right e1.le N0
    have y : 0 ≤ (|K|/c + 1) * (momentNorm d κ n Z + momentNorm d κ n f) := by positivity
    calc |r| ≤ 1/c * (e i * momentNorm d κ n Z + momentNorm d κ n f) := R.trans_eq (by ring)
      _ ≤ 1/c * (momentNorm d κ n Z + momentNorm d κ n f) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by linarith

/-- Every solution of an admissible linear system is of the order of its forcing. -/
theorem Admissible.solve {a b g f Z : ι → Env → ℝ} {r ω : ι → ℝ} (H : Admissible d l a b g)
    (hd : 1 < (d:ℝ)) (S : Solves d l a b g f Z r) (F : Tame d l f ω) :
    Tame d l Z ω ∧ r =O[l] ω := by
  have T : Tame d l Z ω := .of_momentNorm S.meas S.mem fun n => by
    obtain ⟨κ, θ, C, κ0, -, θ1, -, E⟩ := linear_step hd H n
    refine ⟨κ, κ0, _, (F.momentNorm κ n).const_mul_left (C/(1-θ)), ?_⟩
    filter_upwards [E, S.mem (2*n+2), S.centered, F.mem (2*n+2), S.eq] with i E mZ zZ mf e
    have := (E (S.meas i) mZ zZ zZ mf e).1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  obtain ⟨κ, _, C, κ0, -, -, -, E⟩ := linear_step hd H 0
  refine ⟨T, (IsBigO.of_bound C ?_).trans ((T.momentNorm κ 0).add (F.momentNorm κ 0))⟩
  filter_upwards [E, S.mem 2, S.centered, F.mem 2, S.eq] with i E mZ zZ mf e
  rw [Real.norm_of_nonneg (add_nonneg (momentNorm_nonneg κ0) (momentNorm_nonneg κ0))]
  exact (E (S.meas i) mZ zZ zZ mf e).2

end SparseLaw.AmplitudeEdge
