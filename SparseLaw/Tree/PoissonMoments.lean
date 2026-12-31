module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.Independence.Integration

@[expose] public section


/-! Poisson weights and raw moments, the common vocabulary of the tree part.

A normalized input is η + d⁻¹ Σ_{i<n} Xᵢ with n ~ Poisson(d) (`input`, at a fixed count n). Its
moments follow from the shift n·P(n) = d·P(n-1) of the Poisson weights (`poisson_shift`). `Mean`
packages an expectation with its integrability, so that sums, multiples and independent products of
known expectations need no separate integrability proofs. `Raw` collects the first three moments. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SparseLaw

/-- The Poisson weights exp(−d) dⁿ / n! as reals. Mathlib's `poissonMeasure d`
gives `{n}` the mass `ENNReal.ofReal (poissonWeight d n)`. -/
noncomputable def poissonWeight (d : ℝ≥0) (n : ℕ) : ℝ :=
  Real.exp (-d) * (d:ℝ)^n / (n.factorial : ℝ)

lemma poissonWeight_nonneg {d : ℝ≥0} {n : ℕ} : 0 ≤ poissonWeight d n := by
  unfold poissonWeight; positivity

/-- The weights sum to one. -/
lemma hasSum_poissonWeight (d : ℝ≥0) : HasSum (poissonWeight d) 1 :=
  hasSum_one_poissonMeasure d

lemma poissonMeasure_singleton_eq (d : ℝ≥0) (n : ℕ) :
    poissonMeasure d {n} = ENNReal.ofReal (poissonWeight d n) :=
  poissonMeasure_singleton d n

lemma tsum_poissonMeasure_singleton (d : ℝ≥0) : ∑' n, poissonMeasure d {n} = 1 := by
  simp_rw [poissonMeasure_singleton_eq]
  rw [← ENNReal.ofReal_one, ← (hasSum_poissonWeight d).tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => poissonWeight_nonneg) (hasSum_poissonWeight d).summable]

end SparseLaw

namespace SparseLaw.PoissonMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- An expectation together with absolute integrability. -/
structure Mean (μ : Measure Ω) (X : Ω → ℝ) (a : ℝ) : Prop where
  int : Integrable X μ
  eq : (∫ ω, X ω ∂μ) = a

variable {X Y : Ω → ℝ} {a b : ℝ}

/-- Expectations add. -/
lemma Mean.add (h : Mean μ X a) (k : Mean μ Y b) :
    Mean μ (fun ω => X ω + Y ω) (a+b) :=
  ⟨h.int.add k.int, by rw [integral_add h.int k.int, h.eq, k.eq]⟩

/-- Expectations are homogeneous. -/
lemma Mean.scale (h : Mean μ X a) (r : ℝ) :
    Mean μ (fun ω => r * X ω) (r*a) :=
  ⟨h.int.const_mul r, by rw [integral_const_mul, h.eq]⟩

lemma Mean.sub (f : Mean μ X a) (g : Mean μ Y b) :
    Mean μ (fun i => X i - Y i) (a-b) :=
  ⟨f.int.sub g.int, by rw [integral_sub f.int g.int, f.eq, g.eq]⟩

/-- Expectations are monotone. -/
lemma Mean.le (f : Mean μ X a) (g : Mean μ Y b)
    (h : ∀ᵐ i ∂μ, X i ≤ Y i) : a ≤ b := by
  rw [← f.eq, ← g.eq]
  exact integral_mono_ae f.int g.int h

/-- Expectations of independent variables multiply. -/
lemma Mean.mul (h : Mean μ X a) (k : Mean μ Y b) (hi : IndepFun X Y μ) :
    Mean μ (fun ω => X ω * Y ω) (a*b) :=
  ⟨hi.integrable_mul h.int k.int, by
    simpa only [h.eq, k.eq] using! hi.integral_mul_eq_mul_integral h.int.aestronglyMeasurable
      k.int.aestronglyMeasurable⟩

/-- The first three moments of X. -/
structure Raw (μ : Measure Ω) (X : Ω → ℝ) (a b c : ℝ) : Prop where
  one : Mean μ X a
  two : Mean μ (fun ω => X ω ^ 2) b
  three : Mean μ (fun ω => X ω ^ 3) c

/-- The normalized input η + d⁻¹ Σ_{i<n} Xᵢ at a fixed number n of children. -/
noncomputable def input (X : ℕ → Ω → ℝ) (η d : ℝ) (n : ℕ) (ω : Ω) :=
  η + (∑ i ∈ Finset.range n, X i ω) / d

lemma aemeasurable_input {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) (η d : ℝ) (n : ℕ) :
    AEMeasurable (input X η d n) μ := by
  unfold input; fun_prop

/-- Shifting the count produces the falling factorials in the conditional moments. -/
lemma poisson_shift (d : ℝ≥0) (f : ℝ → ℝ) {s : ℝ}
    (h : HasSum (fun n => poissonWeight d n * f n) s) :
    HasSum (fun n => poissonWeight d n * (n : ℝ) * f (n-1:ℝ)) (d*s) := by
  let g := fun n : ℕ => poissonWeight d n * (n : ℝ) * f (n-1:ℝ)
  have hs : HasSum (fun n => g (n+1)) (d*s) := by
    refine (h.mul_left (d : ℝ)).congr_fun fun n => ?_
    simp only [g, poissonWeight, Nat.factorial_succ, pow_succ, Nat.cast_mul,
      Nat.cast_succ, add_sub_cancel_right]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  simpa [g] using (hasSum_nat_add_iff (f := g) 1).mp hs

/-- The Poisson count has mean d. -/
lemma hasSum_count (d : ℝ≥0) : HasSum (fun n => poissonWeight d n * (n:ℝ)) (d:ℝ) := by
  simpa using poisson_shift d (fun _ => 1) (by simpa using hasSum_poissonWeight d : HasSum _ (1:ℝ))

end SparseLaw.PoissonMoments
