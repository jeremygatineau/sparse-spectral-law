module

public import SparseLaw.Edge.Regularizer
public import SparseLaw.EdgeLaw.Unique
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! The stationary equation at η = 0 near the edge q = 1: for q slightly below one there is exactly one
nonzero fixed law of finite mean (`zero_fixed_existsUnique`), and for q ≥ 1 there is none
(`zero_fixed_trivial`).

A nonzero fixed law of mean m is the law of m Y, where Y solves the normalized equation with δ = m² and
τ = 0 (`nonzero_fixed`). So the uniqueness of the normalized law and of δ, `Normalized.unique_q`, gives
uniqueness here. Existence comes from the limit curve of the regularized solutions, `exists_curve`. The
size ε of the neighbourhood depends on d and is not explicit. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.EdgeLaw
open PoissonLaw PoissonMoments Stationary Stationary.Tree AmplitudeEdge

variable {d : ℝ≥0} {q m : ℝ} {ν : Measure ℝ}

/-- Scaling by m turns the normalized equation with δ = m² and τ = 0 into the equation at η = 0. -/
lemma fixed_iff (hd : 0 < (d:ℝ)) (mp : 0 < m) (a : RealLaw) : Fixed d q 0 (a.law.map (m * ·)) ↔
    (∀ᵐ x ∂a.law, 0 ≤ x) ∧ (inputPair d 0 a).map (update q (m^2)) = a.law := by
  obtain ⟨X, R⟩ := exists_on_tree hd a.law
  obtain ⟨_, _⟩ := a
  obtain ⟨mX, rfl⟩ := R
  have mm : Measurable (m * · : ℝ → ℝ) := by fun_prop
  have nn : (∀ᵐ x ∂((poisson d).map X).map (m * ·), 0 ≤ x) ↔ ∀ᵐ x ∂(poisson d).map X, 0 ≤ x := by
    rw [ae_map_iff mm.aemeasurable measurableSet_Ici]
    simp only [mul_nonneg_iff_of_pos_left mp]
  have law : (inputPair d 0 ⟨((poisson d).map X).map (m * ·), inferInstance⟩).map (message q) =
      ((inputPair d 0 ⟨(poisson d).map X, inferInstance⟩).map (update q (m^2))).map (m * ·) := by
    have N := next_law (d := d) (q := q) (δ := m^2) (τ := 0) mX
    have N' := (next_law (d := d) (q := q) (δ := 1) (τ := 0) (mX.const_mul m)).map_eq
    have e : next d q 1 0 (fun w => m * X w) = (m * ·) ∘ next d q (m^2) 0 X := by
      funext w; simp only [next, update, side_mul, Function.comp_apply]; ring_nf
    rw [show message q = update q 1 by funext z; simp [message, update], ← N.map_eq,
      Measure.map_map mm N.measurable, ← e, N']
    simp only [Measure.map_map mm mX]; rfl
  have inj := (MeasurableEquiv.mulLeft₀ m mp.ne').map_measurableEquiv_injective
  exact ⟨fun F => ⟨nn.mp F.nonneg, inj (law.symm.trans F.equation)⟩,
    fun ⟨h, e⟩ => ⟨inferInstance, nn.mpr h, law.trans (by rw [e])⟩⟩

/-- The nonzero fixed laws of finite mean at η = 0 are the laws of m Y, where m > 0 and Y is normalized
with δ = m² and τ = 0. -/
theorem nonzero_fixed (hd : 0 < (d:ℝ)) :
    (Fixed d q 0 ν ∧ Integrable (fun x => x) ν ∧ ν ≠ Measure.dirac 0) ↔
      ∃ (m : ℝ) (a : RealLaw), 0 < m ∧ Normalized d q (m^2) 0 a ∧ ν = a.law.map (m * ·) := by
  constructor
  · rintro ⟨F, hi, h0⟩
    have := F.prob
    obtain ⟨m, hm⟩ : ∃ m, m = ∫ x, x ∂ν := ⟨_, rfl⟩
    have mp : 0 < m := by
      refine hm ▸ (integral_nonneg_of_ae F.nonneg).lt_of_ne fun e => h0 ?_
      have z : id =ᵐ[ν] fun _ => 0 := (integral_eq_zero_iff_of_nonneg_ae F.nonneg hi).mp e.symm
      simpa using Measure.map_congr z
    let a : RealLaw := ⟨ν.map (m⁻¹ * ·), inferInstance⟩
    have back : ν = a.law.map (m * ·) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      simp [Function.comp_def, mp.ne']
    obtain ⟨nn, eq⟩ := (fixed_iff hd mp a).mp (back ▸ F)
    refine ⟨m, a, mp, ⟨nn, (mean_comp ⟨by fun_prop, rfl⟩ measurable_id).mp ?_, eq⟩, back⟩
    simpa [mp.ne'] using (Mean.mk hi hm.symm).scale m⁻¹
  · rintro ⟨m, a, mp, H, rfl⟩
    have mean : Mean (a.law.map (m * ·)) (fun x => x) (m*1) :=
      (mean_comp ⟨by fun_prop, rfl⟩ measurable_id).mp (H.mean.scale m)
    refine ⟨(fixed_iff hd mp a).mpr ⟨H.nonneg, H.equation⟩, mean.int, fun h => ?_⟩
    have := mean.eq
    rw [h, integral_dirac] at this
    linarith

/-- At η = 0 and q ≥ 1 the point mass at zero is the only fixed law of finite mean. -/
theorem zero_fixed_trivial (hd : 1 < (d:ℝ)) (hq : 1 ≤ q) {ν : Measure ℝ} (F : Fixed d q 0 ν)
    (hi : Integrable (fun x => x) ν) : ν = Measure.dirac 0 := by
  by_contra h0
  have dp : 0 < (d:ℝ) := by linarith
  obtain ⟨m, a, mp, H, -⟩ := (nonzero_fixed dp).mp ⟨F, hi, h0⟩
  obtain ⟨r, -, r1, hr⟩ := exists_rate hd
  obtain ⟨K, -, B⟩ := Message.exists_moments hd hr
  obtain ⟨M, -, rfl, δ, τ⟩ := H.message hd hr (by linarith) (sq_nonneg m) le_rfl zero_le_one
  have : 0 < M.δ * M.flux := mul_pos (by rw [δ]; positivity) (Message.flux_low B M).1
  linarith [Message.balance B M]

/-- The normalized curve on the Poisson tree supplies a normalized law for every q ≤ 1 near one. -/
theorem exists_normalized (hd : 1 < (d:ℝ)) : ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℝ, 1-ε ≤ q → q ≤ 1 →
    ∃ (δ : ℝ) (a : RealLaw), 0 ≤ δ ∧ Normalized d q δ 0 a := by
  obtain ⟨δ, Y, S, -⟩ := exists_curve hd
  have ev : ∀ᶠ h in 𝓝[≥] (0:ℝ), ∃ (δ : ℝ) (a : RealLaw), 0 ≤ δ ∧ Normalized d (1-h) δ 0 a := by
    filter_upwards [S.nonneg, S.unit, S.tame.integrable, S.δn, S.eq,
      S.tq.eventually (lt_mem_nhds zero_lt_one)] with h nn u i δ0 e q0
    have mY := S.tame.meas h
    refine ⟨δ h, ⟨(poisson d).map (Y h), inferInstance⟩, δ0,
      (ae_map_iff mY.aemeasurable measurableSet_Ici).mpr nn, (mean_comp ⟨mY, rfl⟩ measurable_id).mp ⟨i, u⟩,
      (next_law mY).map_eq.symm.trans (Measure.map_congr ?_)⟩
    filter_upwards [e, side_nonneg (b := true) nn, side_nonneg (b := false) nn] with w e s t
    simp only [zero_add] at e
    rw [(pointwise q0 δ0 s t e).2.1]
    simp only [next, update, zero_add, mul_right_comm]
  obtain ⟨ε, ε0, hε⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp ev
  refine ⟨ε, ε0, fun q h1 h2 => ?_⟩
  simpa using hε (show 1-q ∈ Set.Icc 0 ε from ⟨by linarith, by linarith⟩)

/-- For q slightly below one the equation at η = 0 has exactly one nonzero fixed law of
finite mean. -/
theorem zero_fixed_existsUnique (hd : 1 < (d:ℝ)) : ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℝ, 1-ε ≤ q → q < 1 →
    ∃! ν : Measure ℝ, Fixed d q 0 ν ∧ Integrable (fun x => x) ν ∧ ν ≠ Measure.dirac 0 := by
  have dp : 0 < (d:ℝ) := by linarith
  obtain ⟨r, -, r1, hr⟩ := exists_rate hd
  obtain ⟨ε₁, p₁, U⟩ := Normalized.unique_q hd
  obtain ⟨ε₂, p₂, E⟩ := exists_normalized hd
  refine ⟨min (min ε₁ ε₂) (1-r), by simp [*], fun q h1 h2 => ?_⟩
  obtain ⟨⟨h3, h4⟩, h5⟩ : (1 - q ≤ ε₁ ∧ 1 - q ≤ ε₂) ∧ 1 - q ≤ 1 - r := by
    simpa only [le_min_iff] using sub_le_comm.mp h1
  obtain ⟨δ, a, δ0, H⟩ := E q (by linarith) h2.le
  have δp : 0 < δ := δ0.lt_of_ne fun e => by
    obtain ⟨M, -, rfl, δ, τ⟩ := H.message hd hr (by linarith) δ0 le_rfl zero_le_one
    obtain ⟨K, -, B⟩ := Message.exists_moments hd hr
    have b := Message.balance B M
    rw [δ, ← e, τ, zero_mul] at b
    linarith
  obtain ⟨m, mp, rfl⟩ : ∃ m, 0 < m ∧ δ = m^2 := ⟨√δ, Real.sqrt_pos.mpr δp, (Real.sq_sqrt δ0).symm⟩
  simp only [nonzero_fixed dp]
  refine ⟨_, ⟨m, a, mp, H, rfl⟩, ?_⟩
  rintro ν ⟨m', b, mp', K, rfl⟩
  obtain ⟨law, e⟩ := U (abs_le.mpr ⟨by linarith, by linarith⟩) le_rfl p₁.le (sq_nonneg _) δ0 K H
  rw [law, (sq_eq_sq₀ mp'.le mp.le).mp e]

end SparseLaw.EdgeLaw
