module

public import SparseLaw.Slope.SkipBranch

@[expose] public section


/-! # The independent geometric distance to the first branch

The residual measure after j trials has mass r^j. Conversely, separating
the first trial from the geometric mixture recovers the one-step equation.
-/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Slightly Stationary
local notation "E" => ENNReal.ofReal

/-- Push the same output law through each possible length. -/
def skipLaw (d : ℝ≥0) (q r : ℝ) (o : RealLaw) : Measure ℝ :=
  Measure.sum fun j : ℕ => ((E r)^j * E (1-r)) •
    o.law.map (fun x => ((d:ℝ)*q)⁻¹^j * x)

variable {d : ℝ≥0} {r s q : ℝ} {a z b o : RealLaw}

/-- Geometric iteration for any measurable transformation. The same
argument applies to a scalar dilation or to a vector of dilations. -/
theorem geometric_map {α : Type*} [MeasurableSpace α] {ν ω : Measure α}
    [IsProbabilityMeasure ν] (hr : r < 1) {T : α → α} {D : ℕ → α → α}
    (f : Measurable T) (m : ∀ j, Measurable (D j)) (i : D 0 = id)
    (e : ∀ j, D j ∘ T = D (j+1)) (g : ∀ j, T ∘ D j = D (j+1)) :
    ν = E (1-r) • ω + E r • ν.map T ↔
    ν = Measure.sum fun j : ℕ => ((E r)^j * E (1-r)) • ω.map (D j) := by
  let B (j : ℕ) := ((E r)^j * E (1-r)) • ω.map (D j)
  constructor
  · intro h
    ext A hA
    have sum (n : ℕ) : (∑ j ∈ Finset.range n, B j A) + (E r)^n * ν.map (D n) A = ν A := by
      induction n with
      | zero => simp [i]
      | succ n ih =>
        have step := congrArg (fun μ : Measure α => μ.map (D n)) h
        rw [Measure.map_add _ _ (m n),Measure.map_smul _ (m n).aemeasurable,
          Measure.map_smul _ (m n).aemeasurable,Measure.map_map (m n) f,e] at step
        rw [Finset.sum_range_succ,← ih,step,add_apply,smul_apply,smul_apply,smul_eq_mul,
          smul_eq_mul,mul_add,pow_succ]
        simp only [B,smul_apply,smul_eq_mul,mul_assoc,add_assoc]
    have zero : Tendsto (fun n => (E r)^n * ν.map (D n) A) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.ofReal_lt_one.mpr hr))
        (fun _ => bot_le)
      intro n
      exact mul_le_of_le_one_right bot_le ((measure_mono (subset_univ _)).trans_eq
        (by rw [Measure.map_apply (m n) MeasurableSet.univ,preimage_univ,measure_univ]))
    have lim := (CompleteLattice.summable (f := fun j => B j A)).hasSum.tendsto_sum_nat.add zero
    simp only [sum,add_zero] at lim
    rw [Measure.sum_apply_of_countable]
    exact tendsto_nhds_unique tendsto_const_nhds lim
  · intro h
    rw [h]
    change Measure.sum B = _ + E r • (Measure.sum B).map _
    ext A hA
    rw [Measure.map_sum f.aemeasurable,add_apply,smul_apply,smul_apply,smul_eq_mul,
      smul_eq_mul,Measure.sum_apply_of_countable,Measure.sum_apply_of_countable,
      tsum_eq_zero_add' CompleteLattice.summable,← ENNReal.tsum_mul_left]
    congr 1
    · simp [B,i]
    apply tsum_congr
    intro j
    unfold B
    rw [Measure.map_smul _ f.aemeasurable, Measure.map_map f (m j), g]
    simp [smul_apply,smul_eq_mul,pow_succ',mul_assoc]

theorem geometric_iff (hr : r < 1) :
    z.law = E (1-r) • o.law + E r • z.law.map (dilate d q) ↔
    z.law = skipLaw d q r o := by
  let D (j : ℕ) := fun x : ℝ => ((d:ℝ)*q)⁻¹^j * x
  have m (j : ℕ) : Measurable (D j) := by unfold D; fun_prop
  have f : Measurable (dilate d q) := by unfold dilate; fun_prop
  have e (j : ℕ) : D j ∘ dilate d q = D (j+1) := by
    ext x
    simp only [D,Function.comp_apply,dilate,div_eq_inv_mul,pow_succ,mul_assoc]
  have g (j : ℕ) : dilate d q ∘ D j = D (j+1) := by
    ext x
    simp only [D,Function.comp_apply,dilate,div_eq_inv_mul,pow_succ',mul_assoc]
  have i : D 0 = id := by ext x; simp [D]
  exact geometric_map hr f m i e g

/-- Both count distributions. The laws z, b and o are those of
the positive message, a positive normalized sum and the output before
the independent geometric number of dilations, respectively. -/
structure Conditioned (d : ℝ≥0) (q : ℝ) (a : RealLaw) (s : ℝ) (z b o : RealLaw) : Prop where
  marks : Split s a z
  survival : s = 1 - Real.exp (-(d*s))
  sums : Split s (mixture d 0 a) b
  counts : tail (d*s.toNNReal) d z 1 = E s • b.law
  thin : z.law = switched q s b
  first : branch d q s z b = E (s*(1-skipProb d s)) • o.law
  skipped : z.law = skipLaw d q (skipProb d s) o
  mass : radial q (mixture d 0 a) = s^2 * radial q b

theorem condition (hd : 1 < (d:ℝ)) (hq : 0 < q)
    (F : Fixed d q 0 a.law) (nz : a.law ≠ Measure.dirac 0) :
    ∃ s z b o, Conditioned d q a s z b o := by
  obtain ⟨s,z,h⟩ := split_exists F.nonneg nz
  have dp := zero_lt_one.trans hd
  obtain ⟨b,i,e⟩ := h.inputs F dp hq
  have eq := h.survival F dp hq
  obtain ⟨o,j,k⟩ := first_branch h F hd hq i e
  exact ⟨s,z,b,o,h,eq,i,e,h.recursion F i,j,
    (geometric_iff (extinction_margin hd h.pos eq).2.1).mp k,i.radial hq⟩

end SparseLaw.Slope.Survival
