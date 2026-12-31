module

public import SparseLaw.Slightly.Nondegenerate
public import SparseLaw.Slightly.Radial

@[expose] public section


/-! # Convergence of the profile

For x > 0 let ν be the fixed law with c = x - 1, which exists and is unique, and let

  G(x) = 4 ∬ XX'/(1+XX') dν dν.

For the radial distribution functions F of models with d = 1 + ε, and for y → x, one has ε⁻² (1 - F(1 - ε
y)) → G(x) as ε → 0 (`profile_seq`). At a continuity point F is the limit of regularized means, so it is
close to one of them with a very small η. These means converge along a subsequence of every subsequence, and
by uniqueness the limit is always G(x). At the other points F lies between its values at close continuity
points. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace SparseLaw.Slightly
open Stationary Stationary.Tree

/-- The fixed law for c, if there is one. -/
def fix (c : ℝ) : Measure ℝ≥0∞ := by
  classical exact if h : ∃ ν, Fixed c ν then h.choose else 0

/-- **The profile.** -/
def G (x : ℝ) : ℝ := 4 * ∫ z, fl z.1 z.2 ∂(fix (x-1)).prod (fix (x-1))

lemma Fixed.eq_fix {c : ℝ} {ν : Measure ℝ≥0∞} (h : Fixed c ν) : fix c = ν := by
  have e : ∃ ν, Fixed c ν := ⟨ν, h⟩
  rw [fix, dite_eq_left e]
  exact e.choose_spec.unique h

/-- A fixed law exists for every x > 0. -/
theorem fix_fixed {x : ℝ} (hx : 0 < x) : Fixed (x-1) (fix (x-1)) := by
  let ε : ℕ → ℝ := fun k => 1/(x+1)*(1/((k:ℝ)+1))
  have e0 k : 0 < ε k := by positivity
  have e1 k : ε k * x < 1 := by
    have : 1/((k:ℝ)+1) ≤ 1 := div_le_one_of_le₀ (by linarith [k.cast_nonneg (α := ℝ)]) (by positivity)
    calc ε k * x = x/(x+1)*(1/((k:ℝ)+1)) := by simp only [ε]; ring
      _ ≤ x/(x+1)*1 := by gcongr
      _ < 1 := by rw [mul_one, div_lt_one (by positivity)]; linarith
  have el : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/(x+1))
  have S : Scale (fun k => (1 + ε k).toNNReal) ε (fun k => (ε k)^3) :=
    ⟨e0, el, fun k => Real.coe_toNNReal _ (by linarith [e0 k]), fun k => pow_pos (e0 k) 3,
      el.congr fun k => by have := (e0 k).ne'; field_simp⟩
  have A := S.approach (y := fun _ => x) tendsto_const_nhds fun k => sub_pos.2 (e1 k)
  obtain ⟨φ, hφ, ρ, r1, r2, r3, r4⟩ := A.exists_limit hx
  obtain ⟨ν, F, -⟩ := Limit.fixed (A.comp hφ.tendsto_atTop) hx ⟨r1, r2, r3, r4⟩
  rwa [F.eq_fix]

lemma G_pos {x : ℝ} (hx : 0 < x) : 0 < G x := by
  have F := fix_fixed hx
  have := F.prob
  set ν := fix (x-1)
  have ae : ∀ᵐ z ∂ν.prod ν, 0 < fl z.1 z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae F.tame.ne,
        Measure.quasiMeasurePreserving_snd.ae F.tame.ne] with z a b
    have := ENNReal.toReal_pos a.1 a.2
    have := ENNReal.toReal_pos b.1 b.2
    unfold fl flow; positivity
  have i : Integrable (fun z : ℝ≥0∞ × ℝ≥0∞ => fl z.1 z.2) (ν.prod ν) :=
    .of_bound fl_meas.aestronglyMeasurable 1 (.of_forall fun z => by
      rw [Real.norm_of_nonneg (fl_mem _ _).1]; exact (fl_mem _ _).2)
  refine mul_pos four_pos ((integral_pos_iff_support_of_nonneg_ae (ae.mono fun z h => le_of_lt h) i).2 ?_)
  exact lt_of_lt_of_le (by simp : (0:ℝ≥0∞) < ν.prod ν univ) (measure_mono_ae (ae.mono fun z h _ => h.ne'))

section
variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} {p : ∀ k, Inputs (Ω k)}
  {d : ℕ → ℝ≥0} {q ε η y : ℕ → ℝ} {x : ℝ}

/-- The regularized means converge to the profile. -/
lemma Approach.profile (A : Approach μ p d q ε η x) (hx : 0 < x) (tiny : ∀ᶠ k in atTop, η k^gam x ≤ (ε k)^2) :
    Tendsto (fun k => ((ε k)^2)⁻¹ * ∫ i, (p k).R (q k) i ∂μ k) atTop (𝓝 (G x)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have A' := A.comp hns
  obtain ⟨φ, hφ, ρ, r1, r2, r3, r4⟩ := A'.exists_limit hx
  have B := A'.comp hφ.tendsto_atTop
  have L : Limit _ _ _ ρ := ⟨r1, r2, r3, r4⟩
  obtain ⟨ν, F, e⟩ := Limit.fixed B hx L
  have := F.prob
  refine ⟨φ, ?_⟩
  have T := Limit.radial B hx L e F ((hns.comp hφ.tendsto_atTop).eventually tiny)
  have g : ∫ z, fl z.1 z.2 ∂ρ.prod ρ = G x := by
    rw [G, F.eq_fix, e, Measure.prod_smul_left, Measure.prod_smul_right, integral_smul_measure,
        integral_smul_measure,
      ENNReal.toReal_ofReal two_pos.le, smul_eq_mul, smul_eq_mul]
    ring
  rw [g] at T
  exact T

variable [∀ k, IsProbabilityMeasure (μ k)] (M : ∀ k, Model (μ k) (d k))
include M

/-- Convergence along continuity points. -/
private lemma profile_cont (e0 : ∀ k, 0 < ε k) (el : Tendsto ε atTop (𝓝 0)) (hd : ∀ k, (d k:ℝ) = 1 + ε k)
    (hy : Tendsto y atTop (𝓝 x)) (hx : 0 < x) (pos : ∀ k, 0 < 1 - ε k*y k) (co : ∀ k,
        ContinuousAt (M k).F (1 - ε k*y k)) :
    Tendsto (fun k => ((ε k)^2)⁻¹ * (1 - (M k).F (1 - ε k*y k))) atTop (𝓝 (G x)) := by
  have g0 := gam_pos hx
  have ex k : ∃ η, 0 < η ∧ η ≤ (ε k)^3 ∧ η^gam x ≤ (ε k)^2 ∧
      |1 - ∫ i, ((M k).inputs (1 - ε k*y k) η).R (1 - ε k*y k) i ∂μ k - (M k).F (1 - ε k*y k)| < (ε k)^3 := by
    have a : ∀ᶠ η : ℝ in 𝓝[>] 0, η ≤ (ε k)^3 :=
        (eventually_le_nhds (pow_pos (e0 k) 3)).filter_mono nhdsWithin_le_nhds
    have b : ∀ᶠ η : ℝ in 𝓝[>] 0, η^gam x ≤ (ε k)^2 := by
      have c := (Real.continuousAt_rpow_const 0 (gam x) (.inr g0.le)).tendsto
      rw [Real.zero_rpow g0.ne'] at c
      exact (c.mono_left nhdsWithin_le_nhds).eventually (eventually_le_nhds (pow_pos (e0 k) 2))
    have c := Metric.tendsto_nhds.1 ((M k).convergence _ (pos k) (co k)) _ (pow_pos (e0 k) 3)
    have o : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
    obtain ⟨η, h⟩ := ((o.and a).and (b.and c)).exists
    exact ⟨η, h.1.1, h.1.2, h.2.1, h.2.2⟩
  choose η n0 n1 n2 n3 using ex
  have A : Approach μ (fun k => (M k).inputs (1 - ε k*y k) (η k)) d (fun k => 1 - ε k*y k) ε η x :=
    ⟨inferInstance, fun k => (M k).law _ _ (pos k) (n0 k), e0, el, hd,
      hy.congr fun k => by have := (e0 k).ne'; field_simp; ring, n0,
      squeeze_zero (fun k => (div_pos (n0 k) (pow_pos (e0 k) 2)).le) (fun k => by
        rw [div_le_iff₀ (pow_pos (e0 k) 2)]; exact (n1 k).trans_eq (by ring)) el⟩
  have T := A.profile hx (.of_forall n2)
  have D : Tendsto (fun k => ((ε k)^2)⁻¹ * (1 - (M k).F (1 - ε k*y k)) -
      ((ε k)^2)⁻¹ * ∫ i, ((M k).inputs (1 - ε k*y k) (η k)).R (1 - ε k*y k) i ∂μ k) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) el
    have h := (n3 k).le
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg _)),
        inv_mul_le_iff₀ (pow_pos (e0 k) 2), Real.norm_eq_abs,
      sub_right_comm]
    exact h.trans_eq (by ring)
  simpa using D.add T

omit [∀ k, IsProbabilityMeasure (μ k)] in
/-- A continuity point close to a given one. -/
private lemma close (k : ℕ) (e0 : 0 < ε k) {a b : ℝ} (h : a < b) : ∃ y ∈ Ioo a b, ContinuousAt (M k).F
    (1 - ε k*y) := by
  have c := (M k).mono.countable_not_continuousAt
  have i : Function.Injective fun y => 1 - ε k*y :=
      fun u v h => mul_left_cancel₀ e0.ne' (sub_right_injective h)
  obtain ⟨y, h1, h2⟩ := ((c.preimage i).dense_compl ℝ).exists_between h
  exact ⟨y, h2, not_not.1 h1⟩

/-- **Convergence of the profile** along sequences. -/
theorem profile_seq (e0 : ∀ k, 0 < ε k) (el : Tendsto ε atTop (𝓝 0)) (hd : ∀ k, (d k:ℝ) = 1 + ε k)
    (hy : Tendsto y atTop (𝓝 x)) (hx : 0 < x) :
    Tendsto (fun k => ((ε k)^2)⁻¹ * (1 - (M k).F (1 - ε k*y k))) atTop (𝓝 (G x)) := by
  have l : Tendsto (fun k => ε k*(y k + 1)) atTop (𝓝 0) := by simpa using el.mul (hy.add_const 1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (l.eventually (gt_mem_nhds one_pos))
  rw [← tendsto_add_atTop_iff_nat N]
  have hN k := hN (k+N) (Nat.le_add_left _ _)
  have r0 (k : ℕ) : 0 < 1/((k:ℝ)+1) := by positivity
  have r1 (k : ℕ) : 1/((k:ℝ)+1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [k.cast_nonneg (α := ℝ)]) (by positivity)
  have rl := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose u hu cu using fun k => close M (k+N) (e0 _) (lt_add_of_pos_right (y (k+N)) (r0 k))
  choose v hv cv using fun k => close M (k+N) (e0 _) (sub_lt_self (y (k+N)) (r0 k))
  have sh := tendsto_add_atTop_nat N
  have ys := hy.comp sh
  have ul : Tendsto u atTop (𝓝 x) := tendsto_of_tendsto_of_tendsto_of_le_of_le ys (by simpa using ys.add rl)
    (fun k => (hu k).1.le) (fun k => (hu k).2.le)
  have vl : Tendsto v atTop (𝓝 x) := tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using ys.sub rl) ys
    (fun k => (hv k).1.le) (fun k => (hv k).2.le)
  have pos k {z : ℝ} (h : z ≤ y (k+N) + 1) : 0 < 1 - ε (k+N)*z :=
    sub_pos.2 ((mul_le_mul_of_nonneg_left h (e0 _).le).trans_lt (hN k))
  have U := profile_cont (fun k => M (k+N)) (fun k => e0 (k+N)) (el.comp sh) (fun k => hd _) ul hx
    (fun k => pos k ((hu k).2.le.trans (by linarith [r1 k]))) cu
  have V := profile_cont (fun k => M (k+N)) (fun k => e0 (k+N)) (el.comp sh) (fun k => hd _) vl hx
    (fun k => pos k ((hv k).2.le.trans (by linarith))) cv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le V U (fun k => ?_) (fun k => ?_)
  · have := (M (k+N)).mono (sub_le_sub_left (mul_le_mul_of_nonneg_left (hv k).2.le (e0 (k+N)).le) 1)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have := (M (k+N)).mono (sub_le_sub_left (mul_le_mul_of_nonneg_left (hu k).1.le (e0 (k+N)).le) 1)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end

end SparseLaw.Slightly
