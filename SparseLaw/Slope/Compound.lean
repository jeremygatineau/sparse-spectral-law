module

public import SparseLaw.Tree.Mixture
public import SparseLaw.Tree.FixedPoint
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section


/-! # Poisson inputs with separate rate and divisor

Thinning changes the rate of the count but leaves the divisor d unchanged.
The same characteristic function controls weak limits with varying widths.
-/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Stationary

def block (r d : ℝ≥0) (v : ℝ) (a : RealLaw) (n : ℕ) :=
  poissonMeasure r {n} • (iidLaw a).map (inputSum d v n)

def compound (r d : ℝ≥0) (v : ℝ) (a : RealLaw) : RealLaw where
  law := Measure.sum (block r d v a)
  prob := by
    constructor
    simp only [Measure.sum_apply_of_countable,block,smul_apply,
      Measure.map_apply (measurable_inputSum d v _) MeasurableSet.univ,
      preimage_univ, measure_univ, smul_eq_mul, mul_one]
    exact tsum_poissonMeasure_singleton r

variable {r d : ℝ≥0} {a : RealLaw}

lemma wave_int {μ : Measure ℝ} [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (t*x*Complex.I)) μ :=
  .of_bound (by fun_prop) 1 (.of_forall fun x => by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])

lemma count_wave (d : ℝ≥0) (v : ℝ) (a : RealLaw) (t : ℝ) (n : ℕ) :
    charFun ((iidLaw a).map (inputSum d v n)) t =
    charFun a.law (t/d)^n * Complex.exp (↑(t*v)*Complex.I) := by
  let X (i : ℕ) := fun z : ℕ → ℝ => z i
  have ind : iIndepFun X (iidLaw a) :=
    indep_coordinates_of_map (fun _ : ℕ => a.law) measurable_id Measure.map_id
  have eq := (ind.restrict (Finset.range n)).charFun_map_fun_finsetSum_eq_prod
    (fun i _ => (measurable_pi_apply i).aemeasurable)
  have E (i : ℕ) : (iidLaw a).map (fun z => z i) = a.law := infinitePi_eval _ _
  simp only [E, Finset.prod_const, Finset.card_range] at eq
  let g := fun z => ∑ i ∈ Finset.range n, X i z
  have m : Measurable g := by unfold g X; fun_prop
  have f : inputSum d v n = (fun x => v+x) ∘ (fun z => (d:ℝ)⁻¹*g z) := by
    ext z
    simp [inputSum,PoissonMoments.input,g,X,div_eq_inv_mul]
  rw [f,← Measure.map_map (by fun_prop) (by fun_prop),charFun_map_const_add,
    charFun_map_mul_comp m.aemeasurable, Real.inner_apply]
  change charFun ((iidLaw a).map (fun z => ∑ i ∈ Finset.range n, X i z)) _ * _ = _
  simp only [X, eq,Pi.pow_apply,div_eq_inv_mul,mul_comm v t]

theorem compound_wave (r d : ℝ≥0) (v : ℝ) (a : RealLaw) (t : ℝ) :
    charFun (compound r d v a).law t =
      Complex.exp ((r:ℝ) * (charFun a.law (t/d)-1)) * Complex.exp (↑(t*v)*Complex.I) := by
  let z := charFun a.law (t/d)
  have h := (NormedSpace.expSeries_div_hasSum_exp ((r:ℝ)*z)).mul_left
    (Complex.exp (-(r:ℝ)))
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add, show (-(↑(r:ℝ) : ℂ)) + ↑(r:ℝ)*z =
    ↑(r:ℝ)*(z-1) by ring] at h
  rw [charFun_apply_real,compound,integral_sum_measure (wave_int (μ := (compound r d v a).law) t)]
  refine HasSum.tsum_eq (((h.mul_right _).congr_fun fun n => ?_))
  rw [block,integral_smul_measure,← charFun_apply_real,count_wave,poissonMeasure_singleton_eq,
    ENNReal.toReal_ofReal poissonWeight_nonneg, Complex.real_smul]
  unfold poissonWeight z
  push_cast
  ring

end SparseLaw.Slope.Survival
