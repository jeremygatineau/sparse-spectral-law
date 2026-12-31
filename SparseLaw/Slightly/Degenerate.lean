module

public import SparseLaw.Slightly.Fixed
public import SparseLaw.Slightly.Limit
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.Independence.Integration

@[expose] public section


/-! # The two kinds of limits, and the first moment

Let ρ be a limit point of ε⁻¹ Law(X) along an approach to d = 1 with parameter x > 0. Either ρ = 2ν for a
fixed law ν with c = x - 1, or ρ is a point mass 2/3 at infinity (`Limit.dichotomy`). The second case needs
x > 1/2 (`Limit.degenerate_large`). For this let m = E X and v = E[V/(V+1)]. Since UV/(1+UV) ≥ (U/(U+1))
(V/(V+1)), the first moment identity gives

  (1-q) m + η = E[V R] ≥ v (m + η - v).

If ρ is the point mass, then v is of order (2/3) ε and m/ε → ∞, so x ≥ 2/3. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace SparseLaw.Slightly
open Stationary

/-- ρ is the limit of ε⁻¹ Law(X) on (0,∞]. -/
structure Limit {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) (X : ∀ k, Ω k → ℝ)
    (ε : ℕ → ℝ)
    (ρ : Measure ℝ≥0∞) : Prop where
  fin : IsFiniteMeasure ρ
  zero : ρ {0} = 0
  pos : 0 < ∫ y, W y ∂ρ
  conv : ∀ f l, Test f l → Tendsto (fun k => (ε k)⁻¹ * ∫ i, f (X k i) ∂μ k) atTop (𝓝 (∫ y, lift f l y ∂ρ))

section one
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℝ≥0} {q η : ℝ} {p : Inputs Ω}

/-- A lower bound for the first moment identity. -/
theorem first_moment_lower (h : Law μ d q η p) [IsProbabilityMeasure μ] (hd : 0 < (d:ℝ)) (hq : 0 < q)
    (hq1 : q ≤ 1)
    (he : 0 < η) : sti μ p.V 1 * (∫ i, p.X q i ∂μ + η - sti μ p.V 1) ≤ (1-q) * ∫ i, p.X q i ∂μ + η := by
  have P := h.positive he
  have mV := h.copies.aemeasurable_snd
  have iV := (h.moments hd hq he).one
  have iv := sti_int mV (P.mono fun i a => a.2.le) one_pos
  have I : IndepFun (fun i => p.U i/(p.U i+1)) (fun i => p.V i - p.V i/(p.V i+1)) μ :=
    h.independent.comp (φ := fun y => y/(y+1)) (ψ := fun y => y - y/(y+1)) (by fun_prop) (by fun_prop)
  have iU : Integrable (fun i => p.U i/(p.U i+1)) μ :=
      sti_int h.copies.aemeasurable_fst (P.mono fun i a => a.1.le) one_pos
  have eU : ∫ i, p.U i/(p.U i+1) ∂μ = sti μ p.V 1 :=
    (h.copies.comp (u := fun y => y/(y+1)) (by fun_prop)).integral_eq
  have E := I.integral_fun_mul_eq_mul_integral iU.aestronglyMeasurable (iV.int.sub iv).aestronglyMeasurable
  have e2 := integral_sub iV.int iv
  rw [iV.eq] at e2
  rw [e2, eU] at E
  obtain ⟨j, F⟩ := first_moment h hd hq he
  refine (le_of_eq E.symm).trans ((integral_mono_ae (I.integrable_mul iU (iV.int.sub iv)) j (P.mono fun i ⟨u,
      v⟩ => ?_)).trans F.le)
  change p.U i/(p.U i+1) * (p.V i - p.V i/(p.V i+1)) ≤ p.V i * (p.U i * p.V i/(q + p.U i * p.V i))
  generalize p.U i = a at *
  generalize p.V i = b at *
  have : a/(a+1) * (b - b/(b+1)) = b * (a*b/((a+1)*(b+1))) := by field_simp; ring
  rw [this]
  gcongr
  nlinarith

/-- The mean of V/(V+1) from below, since V ≥ q X. -/
lemma input_lower (h : Law μ d q η p) [IsProbabilityMeasure μ] (hq : 0 < q) (hq1 : q ≤ 1) (he : 0 < η) :
    q * sti μ (p.X q) 1 ≤ sti μ p.V 1 := by
  have P := h.positive he
  rw [sti, sti, ← integral_const_mul]
  refine integral_mono_ae ((sti_int (h.children 0).aemeasurable_snd h.nonneg one_pos).const_mul _)
    (sti_int h.copies.aemeasurable_snd (P.mono fun i a => a.2.le) one_pos) ?_
  filter_upwards [P, h.nonneg] with i ⟨u, v⟩ x0
  have : q * p.X q i ≤ p.V i := by
    rw [Inputs.X, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_pos (mul_pos u v) v]
  change q * (p.X q i/(p.X q i+1)) ≤ p.V i/(p.V i+1)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg x0 v.le]

end one

section
variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} {p : ∀ k, Inputs (Ω k)}
  {d : ℕ → ℝ≥0} {q ε η : ℕ → ℝ} {x : ℝ} {ρ : Measure ℝ≥0∞}

/-- Limits along subsequences. -/
lemma Limit.comp {X : ∀ k, Ω k → ℝ} (L : Limit μ X ε ρ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Limit (fun k => μ (φ k)) (fun k => X (φ k)) (ε ∘ φ) ρ :=
  ⟨L.fin, L.zero, L.pos, fun f l h => (L.conv f l h).comp hφ⟩

lemma Limit.sti {X : ∀ k, Ω k → ℝ} (L : Limit μ X ε ρ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k => (ε k)⁻¹ * sti (μ k) (X k) t) atTop (𝓝 (∫ y, RR t y ∂ρ)) := L.conv _ _ (Rt_test ht)

/-- **A limit is twice a fixed law, or a point mass at infinity.** -/
theorem Limit.dichotomy (A : Approach μ p d q ε η x) (hx : 0 < x) (L : Limit μ (fun k => (p k).X (q k)) ε ρ) :
    (∃ ν, Fixed (x-1) ν ∧ ρ = ENNReal.ofReal 2 • ν) ∨ (ρ.real {∞} = 2/3 ∧ ρ {∞}ᶜ = 0) := by
  have := L.fin
  have S : Solves (x-1) ρ := solves_of fun t ht => A.limit_equation ht L.conv hx
  have pos : 0 < ρ.real univ := by
    refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
    have := L.pos
    rw [Measure.measure_univ_eq_zero.1 h, integral_zero_measure] at this
    exact this.false
  exact (atoms S L.zero pos).imp (fun h => fixed_of_solves S L.zero h.1 h.2) id

/-- Integrals against a point mass at infinity. -/
lemma degenerate_int (h : ρ.real {∞} = 2/3 ∧ ρ {∞}ᶜ = 0) (f : ℝ≥0∞ → ℝ) : ∫ y, f y ∂ρ = 2/3 * f ∞ := by
  have e : f =ᵐ[ρ] fun _ => f ∞ := by
    filter_upwards [(compl_mem_ae_iff.2 h.2 : {∞}ᶜᶜ ∈ ae ρ)] with y hy
    rw [compl_compl] at hy
    exact congrArg f hy
  have u : ρ univ = ρ {∞} := measure_congr (by
    filter_upwards [(compl_mem_ae_iff.2 h.2 : {∞}ᶜᶜ ∈ ae ρ)] with y hy
    rw [compl_compl] at hy
    exact ⟨fun _ => hy, fun _ => trivial⟩)
  rw [integral_congr_ae e, integral_const, Measure.real, u, smul_eq_mul, ← h.1]; rfl

/-- **The point mass needs x > 1/2.** -/
theorem Limit.degenerate_large (A : Approach μ p d q ε η x) (hx : 0 < x)
    (L : Limit μ (fun k => (p k).X (q k)) ε ρ)
    (h : ρ.real {∞} = 2/3 ∧ ρ {∞}ᶜ = 0) : 1/2 < x := by
  by_contra! hx2
  have a {t : ℝ} (ht : 0 < t) : Tendsto (fun k => (ε k)⁻¹ * Slightly.sti (μ k) ((p k).X (q k)) t) atTop
      (𝓝 (2/3)) := by
    have := L.sti ht
    rwa [degenerate_int h, RR, lift_top, mul_one] at this
  obtain ⟨k, ⟨e1, q1, q2, h1, -, -⟩, a1, a2, a3, r, q3, e2⟩ := ((A.small (e := 1/100) (by norm_num) hx).and
    (((a one_pos).eventually (lt_mem_nhds (by norm_num : (0.66:ℝ) < 2/3))).and
    (((a one_pos).eventually (gt_mem_nhds (by norm_num : (2/3:ℝ) < 0.67))).and
    (((a (by norm_num : (0:ℝ) < 1000)).eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < 2/3))).and
    ((A.rad.eventually (gt_mem_nhds (by linarith : x < 0.51))).and
    ((A.q_lim.eventually (lt_mem_nhds (by norm_num : (0.99:ℝ) < 1))).and
    (A.eps_lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/100))))))))).exists
  have := A.prob k
  have e0 := A.eps k
  have h0 := A.eta k
  have l := A.law k
  have q0 : 0 < q k := by linarith
  have d0 : 0 < (d k:ℝ) := by rw [A.deg]; linarith
  have X0 := l.nonneg
  have mX := A.meas k
  rw [← div_eq_inv_mul, lt_div_iff₀ e0] at a1 a3
  rw [← div_eq_inv_mul, div_lt_iff₀ e0] at a2
  rw [div_lt_iff₀ e0] at r
  have ix : Integrable ((p k).X (q k)) (μ k) := by simpa using l.power q0 h0 1
  have M : 1000 * Slightly.sti (μ k) ((p k).X (q k)) 1000 ≤ ∫ i, (p k).X (q k) i ∂μ k := by
    rw [Slightly.sti, ← integral_const_mul]
    refine integral_mono_ae ((sti_int mX X0 (by norm_num)).const_mul _) ix
        (X0.mono fun i (hi : 0 ≤ (p k).X (q k) i) => ?_)
    change 1000 * ((p k).X (q k) i/((p k).X (q k) i + 1000)) ≤ (p k).X (q k) i
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have F := first_moment_lower l d0 q0 q2.le h0
  have V1 := input_lower l q0 q2.le h0
  have V2 := (input_bounds l (by rw [A.deg]; linarith) (by rw [A.deg]; linarith) (by norm_num : (1/2:ℝ) ≤
      1) h0).1
  have dd : Slightly.sti (μ k) ((p k).X (q k)) (1 * d k) ≤ Slightly.sti (μ k) ((p k).X (q k)) 1 := by
    refine integral_mono_ae (sti_int mX X0 (by positivity)) (sti_int mX X0 one_pos)
        (X0.mono fun i (hi : 0 ≤ (p k).X (q k) i) => ?_)
    have : (1:ℝ) ≤ 1 * d k := by rw [A.deg]; linarith
    change _/_ ≤ _/_
    gcongr
  generalize Slightly.sti (μ k) ((p k).X (q k)) (1 * d k) = b' at *
  generalize Slightly.sti (μ k) ((p k).X (q k)) 1 = b at *
  generalize Slightly.sti (μ k) ((p k).X (q k)) 1000 = b3 at *
  generalize Slightly.sti (μ k) (p k).V 1 = v at *
  generalize ∫ i, (p k).X (q k) i ∂μ k = m at *
  have hE : η k ≤ 0.01 * ε k := by nlinarith
  have v1 : 0.65 * ε k ≤ v := by nlinarith
  have v2 : v ≤ ε k := by
    rw [A.deg] at V2
    have : (1 + ε k) * b' ≤ (1 + 0.01) * (0.67 * ε k) :=
        mul_le_mul (by linarith) (by linarith) (by nlinarith) (by norm_num)
    linarith
  have m1 : 500 * ε k ≤ m := by linarith
  have m0 : 0 < m := by nlinarith
  have s1 : (1 - q k) * m ≤ 0.51 * ε k * m := mul_le_mul_of_nonneg_right r.le m0.le
  have s2 : 0.65 * ε k * (m - ε k) ≤ v * (m + η k - v) :=
      mul_le_mul v1 (by linarith) (by nlinarith) (by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_left m1 e0.le]

end
end SparseLaw.Slightly
