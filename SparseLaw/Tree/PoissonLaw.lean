module

public import SparseLaw.Tools.Coordinates
public import SparseLaw.Tree.PoissonMoments

@[expose] public section


/-! Laws on the line built from a message law, without choosing a probability space.

From a law `a` we form the iid child sequence (`iidLaw`), the law of the input η + d⁻¹ Σ_{i<n} zᵢ with
an independent n ~ Poisson(d) (`mixture`), a pair of independent inputs (`inputPair`) and the
rational update (u, v) ↦ v / (q + h u v) (`update`). The theorem `mecke` is the size-bias identity
E (u - η) F(u) = E y F(u + y/d): by exchangeability the sum over the n children is n times the last
one, and n·P(n) = d·P(n-1) removes it from the count. All moments of the input come from it. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.PoissonLaw
open PoissonMoments

/-- A probability law on ℝ. -/
structure RealLaw where
  law : Measure ℝ
  prob : IsProbabilityMeasure law

attribute [instance] RealLaw.prob

/-- The law of an iid sequence of children. -/
def iidLaw (a : RealLaw) := Measure.infinitePi (fun _ : ℕ => a.law)

instance (a : RealLaw) : IsProbabilityMeasure (iidLaw a) := by unfold iidLaw; infer_instance

variable (d : ℝ≥0) (q h x : ℝ)

/-- The input of a vertex with n children, as a function of the child sequence. -/
def inputSum (n : ℕ) := input (fun i (z : ℕ → ℝ) => z i) h d n

lemma measurable_inputSum (n : ℕ) : Measurable (inputSum d h n) :=
  measurable_const.add (((Finset.range n).measurable_sum (f := fun i (z : ℕ → ℝ) => z i)
    fun i _ => measurable_pi_apply i).div_const _)

/-- The law of the input η + d⁻¹ Σ_{i<n} zᵢ with iid children and n ~ Poisson(d). -/
def mixture (a : RealLaw) : RealLaw where
  law := Measure.sum fun n => poissonMeasure d {n} • (iidLaw a).map (inputSum d h n)
  prob := by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.map_apply (measurable_inputSum d h _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, smul_eq_mul, mul_one]
    exact tsum_poissonMeasure_singleton d

/-- The law of two independent inputs. -/
def inputPair (a : RealLaw) := (mixture d h a).law.prod (mixture d h a).law

/-- The update v / (q + h u v) of a message from its two inputs. -/
def update (z : ℝ × ℝ) := z.2 / (q + h*z.1*z.2)

lemma measurable_update : Measurable (update q h) := by unfold update; fun_prop

/-! ### The Poisson size-bias identity -/

variable (d : ℝ≥0) (η : ℝ) (a : RealLaw)
local notation "A" => inputSum d η
local notation "K" => iidLaw a
local notation "E" => ENNReal.ofReal

private lemma measurable_child_mul (n i : ℕ) {F : ℝ → ℝ≥0∞} (mf : Measurable F) :
    Measurable (fun z : ℕ → ℝ => E (z i) * F (A (n+1) z)) :=
  (measurable_pi_apply (X := fun _ : ℕ => ℝ) i).ennreal_ofReal.mul
    (mf.comp (measurable_inputSum d η (n+1)))

/-- All children contribute equally. -/
private lemma swap_child (n i : ℕ) (hi : i ∈ Finset.range (n+1))
    {F : ℝ → ℝ≥0∞} (mf : Measurable F) :
    (∫⁻ z, E (z i) * F (A (n+1) z) ∂K) = ∫⁻ z, E (z n) * F (A (n+1) z) ∂K := by
  let e := Equiv.swap i n
  let r := fun z : ℕ → ℝ => fun j => z (e j)
  have mr : Measurable r := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hr : (K).map r = K := infinitePi_map_reindex a.law e.injective
  have hA (z) : A (n+1) (r z) = A (n+1) z := by
    unfold inputSum PoissonMoments.input
    congr 2
    refine Finset.sum_bijective e e.bijective ?_ (fun j _ => rfl)
    intro j
    by_cases h : j = i
    · subst j; simp [e, hi]
    by_cases g : j = n
    · subst j; simp [e, hi]
    rw [show e j = j from Equiv.swap_apply_of_ne_of_ne h g]
  have hm := measurable_child_mul d η n i mf
  conv_lhs => rw [← hr, lintegral_map hm mr]
  simp only [hA, show ∀ z, r z i = z n by simp [r, e]]

/-- The last child is independent of the sum of the others. -/
private lemma last_child (n : ℕ) {F : ℝ → ℝ≥0∞} (mf : Measurable F) :
    (∫⁻ z, E (z n) * F (A (n+1) z) ∂K) =
    ∫⁻ u, ∫⁻ y, E y * F (u + y / d) ∂a.law ∂(K).map (A n) := by
  let g := fun z : ℝ × ℝ => E z.2 * F (z.1 + z.2 / d)
  have mg : Measurable g := by unfold g; fun_prop
  have h := (indep_coordinates_of_map (fun _ : ℕ => a.law) measurable_id Measure.map_id
    ).indepFun_finsetSum_of_notMem (fun i => measurable_pi_apply i) (show n ∉ Finset.range n by simp)
  have hi : IndepFun (A n) (fun z => z n) K := by
    simpa [Function.comp_def, inputSum, PoissonMoments.input, Finset.sum_apply, iidLaw] using!
      h.comp (show Measurable (fun u : ℝ => η + u / d) by fun_prop) measurable_id
  have eq := (indepFun_iff_map_prod_eq_prod_map_map (measurable_inputSum d η n).aemeasurable
    (measurable_pi_apply n).aemeasurable).mp hi
  rw [show (K).map (fun z => z n) = a.law from infinitePi_eval _ n] at eq
  rw [← lintegral_prod g mg.aemeasurable, ← eq,
    lintegral_map mg ((measurable_inputSum d η n).prodMk (measurable_pi_apply n))]
  apply lintegral_congr
  intro z
  simp only [g, inputSum, PoissonMoments.input, Finset.sum_range_succ, add_div, add_assoc]

/-- The shift n·P(n) = d·P(n-1) of the Poisson weights. -/
private lemma poisson_succ (hd : 0 < (d : ℝ)) (n : ℕ) :
    poissonMeasure d {n+1} * ((↑(n+1 : ℕ) : ℝ≥0∞) / E d) = poissonMeasure d {n} := by
  rw [poissonMeasure_singleton_eq, poissonMeasure_singleton_eq,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hd,
    ← ENNReal.ofReal_mul poissonWeight_nonneg]
  congr 1
  simp only [poissonWeight, Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

private lemma iidLaw_nonneg (ha : ∀ᵐ y ∂a.law, 0 ≤ y) : ∀ᵐ z ∂K, ∀ i, 0 ≤ z i :=
  ae_all_iff.mpr fun i => ae_of_ae_map (measurable_pi_apply i).aemeasurable (p := fun y => 0 ≤ y)
    (by rw [iidLaw, infinitePi_eval]; exact ha)

/-- Poisson size bias for nonnegative children, with no moment assumptions. -/
theorem mecke (hd : 0 < (d : ℝ)) (ha : ∀ᵐ y ∂a.law, 0 ≤ y)
    {F : ℝ → ℝ≥0∞} (mf : Measurable F) :
    (∫⁻ u, E (u - η) * F u ∂(mixture d η a).law) =
      ∫⁻ u, ∫⁻ y, E y * F (u + y / d) ∂a.law ∂(mixture d η a).law := by
  unfold mixture
  simp only [lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul]
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  have mg : Measurable (fun u => E (u - η) * F u) := by fun_prop
  rw [lintegral_map mg (measurable_inputSum d η 0)]
  simp only [show ∀ z, A 0 z = η by simp [inputSum, PoissonMoments.input], sub_self,
    ENNReal.ofReal_zero, zero_mul, lintegral_zero, mul_zero, zero_add]
  refine tsum_congr fun n => ?_
  rw [lintegral_map mg (measurable_inputSum d η (n+1))]
  have eq : (∫⁻ z, E (A (n+1) z - η) * F (A (n+1) z) ∂K) =
      (∫⁻ z, ∑ i ∈ Finset.range (n+1), E (z i) * F (A (n+1) z) ∂K) / E d := by
    rw [div_eq_mul_inv, ← lintegral_mul_const _
      (Finset.measurable_sum _ fun i _ => measurable_child_mul d η n i mf)]
    apply lintegral_congr_ae
    filter_upwards [iidLaw_nonneg a ha] with z hz
    rw [show A (n+1) z - η = (∑ i ∈ Finset.range (n+1), z i) / d from add_sub_cancel_left _ _,
      ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_sum_of_nonneg (fun i _ => hz i),
      ← Finset.sum_mul, div_eq_mul_inv, mul_right_comm]
  rw [eq, lintegral_finsetSum _ (fun i _ => measurable_child_mul d η n i mf),
    Finset.sum_congr rfl (fun i hi => swap_child d η a n i hi mf), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, last_child d η a n mf, div_eq_mul_inv,
    mul_right_comm _ _ (E d)⁻¹, ← div_eq_mul_inv, ← mul_assoc, poisson_succ d hd]

end SparseLaw.PoissonLaw
