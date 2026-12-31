module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! The quadratic Wasserstein distance on the real line.

`wasserstein₂ ν ρ` is the infimum of the root costs ‖X - Y‖ in L² over the couplings (X,Y) of ν and ρ.
Hence every pair of random variables on one space gives an upper bound (`coupling_bound`). It is used
with the message and its limit W on the same tree.

On the laws with finite second moment it is a metric. Such laws have a coupling with finite cost
(`costs_nonempty`), so the convention `sInf ∅ = 0` does not matter there.

* Triangle inequality: glue two couplings along the common marginal by disintegration, then use
  Minkowski in L².
* Separation: a K-Lipschitz function f satisfies |∫ f dν - ∫ f dρ| ≤ K W₂(ν,ρ), and bounded Lipschitz
  functions determine a law.

No optimal coupling is used. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.Amplitude

/-- The mean square distance of X/M and W. -/
def cost.{u_2} {Ω : Type u_2} [MeasurableSpace Ω] (μ : Measure Ω) (X W : Ω → ℝ) (M : ℝ) :=
  ∫ i, (X i / M - W i)^2 ∂μ

/-- Quadratic Wasserstein distance on square-integrable real laws.
We use this definition only with a supplied finite-cost coupling. -/
def costs (ν ρ : Measure ℝ) : Set ℝ :=
  {r | ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧
    π.map Prod.fst = ν ∧ π.map Prod.snd = ρ ∧
    Integrable (fun z => (z.1-z.2)^2) π ∧ r = Real.sqrt (∫ z, (z.1-z.2)^2 ∂π)}

/-- The infimum of the root costs. -/
def wasserstein₂ (ν ρ : Measure ℝ) : ℝ := sInf (costs ν ρ)

/-! ### Couplings by random variables -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma lpNorm_two {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ = Real.sqrt (∫ w, f w ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hf, Real.sqrt_eq_rpow]
  simp

/-- Two random variables on one space give a coupling with root cost ‖X - Y‖. -/
lemma cost_mem [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (h : MemLp (X - Y) 2 μ) : lpNorm (X - Y) 2 μ ∈ costs (μ.map X) (μ.map Y) := by
  have m := hX.prodMk hY
  have f : AEStronglyMeasurable (fun z : ℝ × ℝ => (z.1-z.2)^2) (μ.map fun w => (X w, Y w)) :=
    (by fun_prop : Measurable _).aestronglyMeasurable
  exact ⟨_, inferInstance, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable m,
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable m,
    (integrable_map_measure f m).mpr h.integrable_sq, by
      rw [lpNorm_two h.aestronglyMeasurable, integral_map m f]; rfl⟩

variable {ν ρ τ : Measure ℝ}

/-- Every coupling is of this form, with the coordinates as random variables. -/
private lemma of_mem {r : ℝ} (h : r ∈ costs ν ρ) : ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧
    MeasurePreserving Prod.fst π ν ∧ MeasurePreserving Prod.snd π ρ ∧
    MemLp (Prod.fst - Prod.snd : ℝ × ℝ → ℝ) 2 π ∧
    r = lpNorm (Prod.fst - Prod.snd : ℝ × ℝ → ℝ) 2 π := by
  obtain ⟨π, p, a, b, i, rfl⟩ := h
  have m : AEStronglyMeasurable (Prod.fst - Prod.snd : ℝ × ℝ → ℝ) π :=
    (measurable_fst.sub measurable_snd).aestronglyMeasurable
  exact ⟨π, p, ⟨measurable_fst, a⟩, ⟨measurable_snd, b⟩, (memLp_two_iff_integrable_sq m).mpr i,
    (lpNorm_two m).symm⟩

lemma costs_nonneg {r : ℝ} (hr : r ∈ costs ν ρ) : 0 ≤ r := by
  obtain ⟨_, _, _, _, _, rfl⟩ := hr
  exact Real.sqrt_nonneg _

/-- Every coupling gives an upper bound. -/
theorem wasserstein_le_of_mem {r : ℝ} (hr : r ∈ costs ν ρ) : wasserstein₂ ν ρ ≤ r :=
  csInf_le ⟨0, fun _ h => costs_nonneg h⟩ hr

/-- Nonnegativity holds for all measures, by the convention `sInf ∅ = 0`. -/
theorem wasserstein_nonneg (ν ρ : Measure ℝ) : 0 ≤ wasserstein₂ ν ρ :=
  Real.sInf_nonneg fun _ h => costs_nonneg h

/-- The distance of the laws is at most the L² distance of the random variables. -/
theorem coupling_bound [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    wasserstein₂ (μ.map X) (μ.map Y) ≤ lpNorm (X - Y) 2 μ :=
  wasserstein_le_of_mem (cost_mem hX.aestronglyMeasurable.aemeasurable
    hY.aestronglyMeasurable.aemeasurable (hX.sub hY))

/-! ### The metric on laws with finite second moment -/

private lemma memLp_id_two (h : Integrable (fun x : ℝ => x^2) ν) : MemLp id 2 ν :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr h

/-- Laws with finite second moment have a coupling with finite cost, the independent one. -/
theorem costs_nonempty [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hν : Integrable (fun x : ℝ => x^2) ν) (hρ : Integrable (fun x : ℝ => x^2) ρ) :
    (costs ν ρ).Nonempty := by
  have p := measurePreserving_fst (μ := ν) (ν := ρ)
  have q := measurePreserving_snd (μ := ν) (ν := ρ)
  have M := cost_mem p.aemeasurable q.aemeasurable
    (((memLp_id_two hν).comp_measurePreserving p).sub ((memLp_id_two hρ).comp_measurePreserving q))
  rw [p.map_eq, q.map_eq] at M
  exact ⟨_, M⟩

private lemma swap_mem {r : ℝ} (hr : r ∈ costs ν ρ) : r ∈ costs ρ ν := by
  obtain ⟨π, _, p, q, h, rfl⟩ := of_mem hr
  rw [lpNorm_sub_comm, ← p.map_eq, ← q.map_eq]
  exact cost_mem q.aemeasurable p.aemeasurable (by simpa using h.neg)

/-- A K-Lipschitz test function moves by at most K · W₂. -/
theorem abs_integral_sub_le_wasserstein [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hν : Integrable (fun x : ℝ => x^2) ν) (hρ : Integrable (fun x : ℝ => x^2) ρ)
    {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) :
    |∫ x, f x ∂ν - ∫ x, f x ∂ρ| ≤ K * wasserstein₂ ν ρ := by
  have int {σ : Measure ℝ} [IsProbabilityMeasure σ] (h : Integrable (fun x : ℝ => x^2) σ) :
      Integrable f σ := by
    refine Integrable.mono' ((integrable_const |f 0|).add
      (((memLp_id_two h).integrable one_le_two).abs.const_mul (K:ℝ)))
      hf.continuous.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have l := hf.dist_le_mul x 0
    simp only [Real.dist_eq, sub_zero] at l
    have t := abs_sub_abs_le_abs_sub (f x) (f 0)
    simp only [Real.norm_eq_abs, Pi.add_apply, id]
    linarith
  have step : ∀ r ∈ costs ν ρ, |∫ x, f x ∂ν - ∫ x, f x ∂ρ| ≤ K * r := by
    intro r hr
    obtain ⟨π, _, p, q, h, rfl⟩ := of_mem hr
    have i : Integrable (fun z => f z.1) π := p.integrable_comp_of_integrable (int hν)
    have j : Integrable (fun z => f z.2) π := q.integrable_comp_of_integrable (int hρ)
    have mf (σ : Measure ℝ) := hf.continuous.aestronglyMeasurable (μ := σ)
    rw [← p.map_eq, ← q.map_eq, integral_map p.aemeasurable (mf _), integral_map q.aemeasurable (mf _),
      ← integral_sub i j]
    calc _ ≤ ∫ z, |f z.1 - f z.2| ∂π := abs_integral_le_integral_abs
      _ ≤ ∫ z, (K:ℝ) * ‖(Prod.fst - Prod.snd : ℝ × ℝ → ℝ) z‖ ∂π :=
          integral_mono (i.sub j).abs ((h.integrable one_le_two).norm.const_mul _) fun z => by
            simpa [Real.dist_eq] using hf.dist_le_mul z.1 z.2
      _ ≤ _ := by
          rw [integral_const_mul, ← lpNorm_one_eq_integral_norm h.aestronglyMeasurable]
          exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono h.eLpNorm_ne_top
            (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)) K.coe_nonneg
  rw [wasserstein₂, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg K.coe_nonneg]
  refine le_csInf ((costs_nonempty hν hρ).smul_set) ?_
  rintro _ ⟨r, hr, rfl⟩
  exact step r hr

/-- W₂ separates laws in P₂(ℝ). -/
theorem eq_of_wasserstein_eq_zero [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hν : Integrable (fun x : ℝ => x^2) ν) (hρ : Integrable (fun x : ℝ => x^2) ρ)
    (h : wasserstein₂ ν ρ = 0) : ν = ρ := by
  let a : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  let b : ProbabilityMeasure ℝ := ⟨ρ, inferInstance⟩
  have T : Tendsto (fun _ : ℕ => a) atTop (𝓝 b) :=
    tendsto_iff_forall_lipschitz_integral_tendsto.mpr fun f _ ⟨K, hK⟩ => by
      have k := abs_integral_sub_le_wasserstein hν hρ hK
      rw [h, mul_zero, abs_nonpos_iff, sub_eq_zero] at k
      exact (tendsto_const_nhds (x := ∫ x, f x ∂ν)).trans_eq (congrArg 𝓝 k)
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique tendsto_const_nhds T)

/-- Couplings (x,z) of (ν,ρ) and (z,y) of (ρ,τ) glue to one law of (z,x,y), in which x and y are
independent given z. By Minkowski the root cost of (x,y) is at most the sum of the two. -/
private lemma glue {r s : ℝ} (hr : r ∈ costs ν ρ) (hs : s ∈ costs ρ τ) :
    ∃ t ∈ costs ν τ, t ≤ r + s := by
  obtain ⟨π₁, _, p₁, q₁, h₁, rfl⟩ := of_mem (swap_mem hr)
  obtain ⟨π₂, _, p₂, q₂, h₂, rfl⟩ := of_mem hs
  have : IsProbabilityMeasure ρ := p₂.map_eq ▸ inferInstance
  have e₁ : ρ ⊗ₘ π₁.condKernel = π₁ := by
    conv_lhs => rw [← p₁.map_eq]
    exact π₁.disintegrate π₁.condKernel
  have e₂ : ρ ⊗ₘ π₂.condKernel = π₂ := by
    conv_lhs => rw [← p₂.map_eq]
    exact π₂.disintegrate π₂.condKernel
  let γ : Measure (ℝ × ℝ × ℝ) := ρ ⊗ₘ (π₁.condKernel ×ₖ π₂.condKernel)
  have g₁ : MeasurePreserving (Prod.map id Prod.fst) γ π₁ := ⟨by fun_prop, by
    rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod, e₁]⟩
  have g₂ : MeasurePreserving (Prod.map id Prod.snd) γ π₂ := ⟨by fun_prop, by
    rw [← Measure.compProd_map measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod, e₂]⟩
  have k₁ := h₁.comp_measurePreserving g₁
  have k₂ := h₂.comp_measurePreserving g₂
  have x := q₁.comp g₁
  have y := q₂.comp g₂
  have split : (Prod.snd ∘ Prod.map id Prod.fst - Prod.snd ∘ Prod.map id Prod.snd : ℝ × ℝ × ℝ → ℝ) =
      -((Prod.fst - Prod.snd) ∘ Prod.map id Prod.fst) +
        (Prod.fst - Prod.snd) ∘ Prod.map id Prod.snd := by
    funext w; simp
  have M := cost_mem x.aemeasurable y.aemeasurable (split ▸ k₁.neg.add k₂)
  rw [x.map_eq, y.map_eq] at M
  refine ⟨_, M, ?_⟩
  have N := lpNorm_add_le k₁.neg (g := (Prod.fst - Prod.snd) ∘ Prod.map id Prod.snd) one_le_two
  have c {π : Measure (ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → ℝ × ℝ} (g : MeasurePreserving φ γ π)
      (h : MemLp (Prod.fst - Prod.snd : ℝ × ℝ → ℝ) 2 π) :
      lpNorm ((Prod.fst - Prod.snd) ∘ φ) 2 γ = lpNorm (Prod.fst - Prod.snd : ℝ × ℝ → ℝ) 2 π :=
    congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving h.aestronglyMeasurable g)
  rwa [← split, lpNorm_neg, c g₁ h₁, c g₂ h₂] at N

/-- The triangle inequality on P₂(ℝ). -/
theorem wasserstein_triangle [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure τ] (hν : Integrable (fun x : ℝ => x^2) ν)
    (hρ : Integrable (fun x : ℝ => x^2) ρ) (hτ : Integrable (fun x : ℝ => x^2) τ) :
    wasserstein₂ ν τ ≤ wasserstein₂ ν ρ + wasserstein₂ ρ τ := by
  refine sub_le_iff_le_add.mp (le_csInf (costs_nonempty hν hρ) fun r hr => ?_)
  refine sub_le_comm.mp (le_csInf (costs_nonempty hρ hτ) fun s hs => ?_)
  obtain ⟨t, ht, le⟩ := glue hr hs
  linarith [wasserstein_le_of_mem ht]

end SparseLaw.Amplitude
