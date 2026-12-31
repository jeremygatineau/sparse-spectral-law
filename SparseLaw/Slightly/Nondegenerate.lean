module

public import SparseLaw.Slightly.Closed
public import SparseLaw.Slightly.Continuity
public import SparseLaw.Slightly.Degenerate

@[expose] public section


/-! # Every limit is twice a fixed law

Let ρ be a limit point of ε⁻¹ Law(X) for the parameter x > 0. Then ρ = 2ν with a fixed law ν for c = x - 1
(`Limit.fixed`). Suppose that ρ is the point mass at infinity. Then x > 1/2. Let g(ρ) = ρ(X/(X+1) -
X/(X+2)). It is zero for the point mass and positive for a fixed law. Before the limit g is a continuous
function of the radius. It tends to zero at x, and to a positive number at 1/2 along a subsequence. So each
small s > 0 is the value of g at a radius between 1/2 and x, and in the limit d → 1 there is a fixed law
with 2g = s and c in [-1/2, x-1]. As s → 0 these laws have a limit point, which is a fixed law with g = 0.
This is a contradiction. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace SparseLaw.Slightly
open Stationary Stationary.Tree

/-- The mean of X/(X+1) - X/(X+2). -/
def gap (ρ : Measure ℝ≥0∞) : ℝ := ∫ X, RR 1 X ∂ρ - ∫ X, RR 2 X ∂ρ

variable {c x : ℝ} {ν ρ : Measure ℝ≥0∞}

lemma Fixed.gap_pos (h : Fixed c ν) : 0 < gap ν := by
  have := h.prob
  have i1 : Integrable (RR 1) ν := RR_int measurable_id one_pos
  have i2 : Integrable (RR 2) ν := RR_int measurable_id two_pos
  have p {X : ℝ≥0∞} (h0 : X ≠ 0) (h1 : X ≠ ∞) : 0 < RR 1 X - RR 2 X := by
    have := ENNReal.toReal_pos h0 h1
    simp only [RR, lift_of _ _ h1, Rt]
    rw [sub_pos]
    gcongr; norm_num
  have ae : ∀ᵐ X ∂ν, X ≠ 0 ∧ X ≠ ∞ := by
    have a : ∀ᵐ X ∂ν, X ≠ 0 := by simpa [ae_iff] using h.zero
    have b : ∀ᵐ X ∂ν, X ≠ ∞ := by simpa [ae_iff] using h.top
    exact a.and b
  rw [gap, ← integral_sub i1 i2]
  refine (integral_pos_iff_support_of_nonneg_ae (ae.mono fun X hX => (p hX.1 hX.2).le) (i1.sub i2)).2 ?_
  refine lt_of_lt_of_le (by simp : (0:ℝ≥0∞) < ν univ)
      (measure_mono_ae (ae.mono fun X hX _ => (p hX.1 hX.2).ne'))

lemma gap_two : gap (ENNReal.ofReal 2 • ν) = 2 * gap ν := by
  simp only [gap, integral_smul_measure, ENNReal.toReal_ofReal two_pos.le, smul_eq_mul]; ring

lemma gap_degenerate (h : ρ.real {∞} = 2/3 ∧ ρ {∞}ᶜ = 0) : gap ρ = 0 := by
  rw [gap, degenerate_int h, degenerate_int h, RR, RR, lift_top, lift_top, sub_self]

/-- The gap of a fixed law with bounded c ≥ -1/2 is bounded below. -/
lemma gap_away {C : ℝ} {cs : ℕ → ℝ} {νs : ℕ → Measure ℝ≥0∞} (h : ∀ n, Fixed (cs n) (νs n)) (hc : ∀ n,
    cs n ∈ Icc (-(1/2)) C)
    (g : Tendsto (fun n => gap (νs n)) atTop (𝓝 0)) : False := by
  have p n := (h n).prob
  obtain ⟨c, -, φ, hφ, lc⟩ := isCompact_Icc.tendsto_subseq hc
  obtain ⟨ν, pν, ψ, hψ, w⟩ := weak_subseq fun n => νs (φ n)
  have F : Fixed c ν := closed (fun n => h (φ (ψ n))) (fun n => (hc _).1) (lc.comp hψ.tendsto_atTop) w
  have l := (w _ (RR_cont one_pos)).sub (w _ (RR_cont two_pos))
  exact F.gap_pos.ne' (tendsto_nhds_unique l ((g.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop))

/-- Degrees and regularizations on the way to d = 1. -/
structure Scale (d : ℕ → ℝ≥0) (ε η : ℕ → ℝ) : Prop where
  eps : ∀ k, 0 < ε k
  eps_lim : Tendsto ε atTop (𝓝 0)
  deg : ∀ k, (d k : ℝ) = 1 + ε k
  eta : ∀ k, 0 < η k
  eta_lim : Tendsto (fun k => η k/(ε k)^2) atTop (𝓝 0)

variable {d : ℕ → ℝ≥0} {ε η : ℕ → ℝ}

lemma Scale.comp (S : Scale d ε η) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : Scale (d ∘ φ) (ε ∘ φ) (η ∘ φ) :=
  ⟨fun _ => S.eps _, S.eps_lim.comp hφ, fun _ => S.deg _, fun _ => S.eta _, S.eta_lim.comp hφ⟩

lemma Scale.dpos (S : Scale d ε η) (k : ℕ) : 0 < (d k : ℝ) := by rw [S.deg]; linarith [S.eps k]

/-- The approach on the Poisson tree with prescribed radii. -/
lemma Scale.approach (S : Scale d ε η) {y : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 x)) (h : ∀ k, 0 < 1 - ε k * y k) :
    Approach (fun k => poisson (d k)) (fun k => inputs (d k) (1 - ε k * y k) (η k)) d
        (fun k => 1 - ε k * y k) ε η x where
  prob _ := inferInstance
  law k := inputs_law (S.dpos k) (h k) (S.eta k)
  eps := S.eps
  eps_lim := S.eps_lim
  deg := S.deg
  rad := hy.congr fun k => by have := (S.eps k).ne'; field_simp; ring
  eta := S.eta
  eta_lim := S.eta_lim

/-- The gap before the limit, as a function of the radius. -/
def preGap (d : ℝ≥0) (ε η y : ℝ) : ℝ := ε⁻¹ * (treeSti d η 1 (1 - ε*y) - treeSti d η 2 (1 - ε*y))

lemma preGap_cont {d : ℝ≥0} {ε η M : ℝ} (hd : 0 < (d:ℝ)) (he : 0 < η) (e0 : 0 < ε) (hM : ε * M < 1) :
    ContinuousOn (preGap d ε η) (Iic M) := by
  have m : MapsTo (fun y => 1 - ε*y) (Iic M) (Ioi 0) := fun y (hy : y ≤ M) => by
    have := mul_le_mul_of_nonneg_left hy e0.le
    change 0 < 1 - ε*y
    linarith
  have c : ContinuousOn (fun y => 1 - ε*y) (Iic M) := by fun_prop
  exact (((sti_cont hd he one_pos).comp c m).sub ((sti_cont hd he two_pos).comp c m)).const_mul _

/-- The gap converges with the law. -/
lemma Limit.gap_lim {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} {p : ∀ k,
    Inputs (Ω k)} {q : ℕ → ℝ}
    (A : Approach μ p d q ε η x) (hq : ∀ k, 0 < q k) (L : Limit μ (fun k => (p k).X (q k)) ε ρ) :
    Tendsto (fun k => preGap (d k) (ε k) (η k) ((1 - q k)/ε k)) atTop (𝓝 (gap ρ)) := by
  refine ((L.sti one_pos).sub (L.sti two_pos)).congr fun k => ?_
  have := A.prob k
  have e := (A.eps k).ne'
  have d0 : 0 < (d k : ℝ) := by rw [A.deg]; linarith [A.eps k]
  rw [preGap, mul_div_cancel₀ _ e, sub_sub_cancel, sti_tree (A.law k) d0 (hq k) (A.eta k),
      sti_tree (A.law k) d0 (hq k) (A.eta k),
    mul_sub]

/-- Limit points on the Poisson tree, with the gap. -/
lemma Scale.limit (S : Scale d ε η) {y : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 x)) (h : ∀ k, 0 < 1 - ε k * y k)
    (hx : 0 < x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ, ((∃ ν, Fixed (x-1) ν ∧ ρ = ENNReal.ofReal 2 • ν) ∨
        (ρ.real {∞} = 2/3 ∧ ρ {∞}ᶜ = 0) ∧ 1/2 < x) ∧
      Tendsto (fun k => preGap (d (φ k)) (ε (φ k)) (η (φ k)) (y (φ k))) atTop (𝓝 (gap ρ)) := by
  have A := S.approach hy h
  obtain ⟨φ, hφ, ρ, r1, r2, r3, r4⟩ := A.exists_limit hx
  have A' := A.comp hφ.tendsto_atTop
  have L : Limit (fun k => poisson (d (φ k)))
      (fun k => (inputs (d (φ k)) (1 - ε (φ k) * y (φ k)) (η (φ k))).X (1 - ε (φ k) * y (φ k))) (ε ∘ φ) ρ :=
          ⟨r1, r2, r3, r4⟩
  refine ⟨φ, hφ, ρ, (Limit.dichotomy A' hx L).imp id fun g => ⟨g, Limit.degenerate_large A' hx L g⟩, ?_⟩
  refine (Limit.gap_lim A' (fun k => h _) L).congr fun k => ?_
  have := (S.eps (φ k)).ne'
  simp only [Function.comp_apply]
  congr 1; field_simp; ring

/-- Intermediate values: fixed laws with a prescribed small gap. -/
private lemma intermediate (S : Scale d ε η) {M : ℝ} (hM : ∀ k, ε k * M < 1) {z : ℕ → ℝ} (hz : ∀ k,
    z k ∈ Icc (1/2) M)
    (h0 : Tendsto (fun k => preGap (d k) (ε k) (η k) (z k)) atTop (𝓝 0)) {s0 : ℝ}
    (h1 : Tendsto (fun k => preGap (d k) (ε k) (η k) (1/2)) atTop (𝓝 s0)) {s : ℝ} (hs : 0 < s)
        (hs' : s < s0) :
    ∃ c ν, c ∈ Icc (-(1/2)) (M-1) ∧ Fixed c ν ∧ 2 * gap ν = s := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
      ((h0.eventually (gt_mem_nhds hs)).and (h1.eventually (lt_mem_nhds hs')))
  have ex k : ∃ y ∈ Icc (1/2) (z (k+N)), preGap (d (k+N)) (ε (k+N)) (η (k+N)) y = s := by
    obtain ⟨a, b⟩ := hN (k+N) (Nat.le_add_left _ _)
    exact intermediate_value_Icc' (hz _).1 ((preGap_cont (S.dpos _) (S.eta _) (S.eps _) (hM _)).mono
      fun y hy => hy.2.trans (hz _).2) ⟨a.le, b.le⟩
  choose y hy e using ex
  obtain ⟨x, hx, φ, hφ, l⟩ :=
      isCompact_Icc.tendsto_subseq fun k => (⟨(hy k).1, (hy k).2.trans (hz _).2⟩ : y k ∈ Icc (1/2) M)
  have sh : Tendsto (fun k => φ k + N) atTop atTop := (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
  have pos k : 0 < 1 - (ε ∘ fun k => φ k + N) k * (y ∘ φ) k := by
    have := mul_le_mul_of_nonneg_left ((hy (φ k)).2.trans (hz _).2) (S.eps (φ k + N)).le
    have := hM (φ k + N)
    exact sub_pos.2 (by simp only [Function.comp_apply]; linarith)
  obtain ⟨ψ, hψ, ρ, D, G⟩ := (S.comp sh).limit l pos (by linarith [hx.1])
  have g : gap ρ = s := tendsto_nhds_unique G (tendsto_const_nhds.congr fun k => (e (φ (ψ k))).symm)
  rcases D with ⟨ν, F, rfl⟩ | ⟨h, -⟩
  · exact ⟨x-1, ν, ⟨by linarith [hx.1], by linarith [hx.2]⟩, F, by rw [← g, gap_two]⟩
  · rw [gap_degenerate h] at g; exact absurd g hs.ne

/-- **Every limit is twice a fixed law.** -/
theorem Limit.fixed {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} {p : ∀ k,
    Inputs (Ω k)} {q : ℕ → ℝ}
    (A : Approach μ p d q ε η x) (hx : 0 < x) (L : Limit μ (fun k => (p k).X (q k)) ε ρ) :
    ∃ ν, Fixed (x-1) ν ∧ ρ = ENNReal.ofReal 2 • ν := by
  refine (L.dichotomy A hx).resolve_right fun h => ?_
  have x2 := L.degenerate_large A hx h
  have S : Scale d ε η := ⟨A.eps, A.eps_lim, A.deg, A.eta, A.eta_lim⟩
  have e1 : ∀ᶠ k in atTop, ε k * (x+1) < 1 := by
    have := A.eps_lim.mul_const (x+1)
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds one_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (e1.and ((A.q_lim.eventually (lt_mem_nhds one_pos)).and
    ((A.rad.eventually (lt_mem_nhds x2)).and (A.rad.eventually (gt_mem_nhds (lt_add_one x))))))
  have hN k := hN (k+N) (Nat.le_add_left _ _)
  have sh := tendsto_add_atTop_nat N
  have T := S.comp sh
  have half : ∀ k, 0 < 1 - (ε ∘ fun k => k + N) k * (1/2) := fun k => by
    have := (hN k).1
    have := mul_le_mul_of_nonneg_left (by linarith : 1/2 ≤ x+1) (S.eps (k+N)).le
    exact sub_pos.2 (by simp only [Function.comp_apply]; linarith)
  obtain ⟨φ, hφ, ρ', D, G⟩ := T.limit (y := fun _ => 1/2) tendsto_const_nhds half (by norm_num)
  obtain ⟨ν', F, e⟩ := D.resolve_right fun h => lt_irrefl _ h.2
  have g0 : 0 < gap ρ' := by rw [e, gap_two]; linarith [F.gap_pos]
  have Z := (Limit.gap_lim (A.comp sh) (fun k => (hN k).2.1) (L.comp sh)).comp hφ.tendsto_atTop
  rw [gap_degenerate h] at Z
  have key (n : ℕ) := intermediate (T.comp hφ.tendsto_atTop) (M := x+1) (fun k => (hN (φ k)).1)
    (z := fun k => (1 - q (φ k + N))/ε (φ k + N)) (fun k => ⟨(hN (φ k)).2.2.1.le, (hN (φ k)).2.2.2.le⟩) Z G
    (s := gap ρ'/((n:ℝ)+2)) (by positivity) (div_lt_self g0 (by linarith [n.cast_nonneg (α := ℝ)]))
  choose cs νs hc hF hg using key
  refine gap_away hF hc ?_
  have l : Tendsto (fun n : ℕ => gap ρ'/2/((n:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine l.congr fun n => ?_
  have := hg n
  rw [div_right_comm, ← this]; ring

end SparseLaw.Slightly
