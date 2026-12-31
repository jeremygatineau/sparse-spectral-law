module

public import SparseLaw.MessageLaw.Base
public import SparseLaw.MessageLaw.Amplify
public import SparseLaw.MessageLaw.Regular

@[expose] public section


/-! # Uniform upper and lower tail estimates for the stationary input -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace SparseLaw.MessageLaw
open Stationary Stationary.Tree PoissonMoments

variable {d : ℝ≥0} {l u : ℝ}

/-- Prescribe a Poisson count large enough that sizable children force the input above T. -/
theorem input_large (hd : 1 < (d:ℝ)) (hl : 1/(d:ℝ) < l) (hu : 0 < u) (hu' : u < 1)
    (T : ℝ) : ∃ m : ℝ, 0 < m ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ q ∈ Set.Icc l u,
      m ≤ (poisson d).real {w | T ≤ (inputs d q η).V w} := by
  have dp := zero_lt_one.trans hd
  have lp := (one_div_pos.mpr dp).trans hl
  obtain ⟨c,hc,big⟩ := sizable hd hl hu hu'
  obtain ⟨k,hk⟩ := exists_nat_gt (T*d/c)
  refine ⟨poissonWeight d k * c^k, by unfold poissonWeight; positivity, ?_⟩
  filter_upwards [big,self_mem_nhdsWithin] with η h (he : 0 < η) q hq
  let x := stationary d q η
  have mx := (stationary_spec dp (lp.trans_le hq.1) he).1
  have S := (root_step d η mx).2
  have mv : Measurable (inputs d q η).V := measurable_branchInput d η mx true
  have z : MeasurableSet (Ici T) := measurableSet_Ici
  have int {Y : Env → ℝ} (mY : Measurable Y) :
      (∫ w, (Ici T).indicator 1 (Y w) ∂poisson d) =
      (poisson d).real {w | T ≤ Y w} := integral_indicator_one (mY z)
  have H := S.mix.hasSum_integral mv.aemeasurable
    (fun i => (S.measurable i).aemeasurable) (measurable_one.indicator z)
    ((integrable_const 1).indicator (mv z))
  change HasSum _ (∫ w, (Ici T).indicator 1 ((inputs d q η).V w) ∂poisson d) at H
  rw [int mv] at H
  have mi (n : ℕ) : Measurable (input (childMessage x) η d n) :=
    measurable_const.add ((Finset.measurable_fun_sum (Finset.range n)
      fun i _ => S.measurable i).div_const (d:ℝ))
  have lower := sum_le_hasSum ({k} : Finset ℕ) (fun n _ => by
    rw [int (mi n)]
    exact mul_nonneg poissonWeight_nonneg measureReal_nonneg) H
  rw [Finset.sum_singleton, int (mi k)] at lower
  refine le_trans (mul_le_mul_of_nonneg_left ?_ poissonWeight_nonneg) lower
  have sub : (⋂ i ∈ Finset.range k, childMessage x i ⁻¹' Ioi c) ⊆
      {w | T ≤ input (childMessage x) η d k w} := by
    intro w hw
    have hs : (k:ℝ)*c ≤ ∑ i ∈ Finset.range k, childMessage x i w := by
      simpa using Finset.sum_le_sum (s := Finset.range k) (f := fun _ => c)
        (g := fun i => childMessage x i w) fun i hi => le_of_lt (mem_iInter₂.mp hw i hi)
    exact le_add_of_nonneg_of_le he.le ((le_div_iff₀ dp).mpr
      (((div_lt_iff₀ hc).mp hk).le.trans hs))
  refine le_trans ?_ (measureReal_mono sub)
  have a (i) : poisson d (childMessage x i ⁻¹' Ioi c) = poisson d {w | c < x w} :=
    (S.children i).measure_mem_eq measurableSet_Ioi
  rw [measureReal_def, S.iid.measure_inter_preimage_eq_mul (Finset.range k)
    (sets := fun _ => Ioi c) fun _ _ => measurableSet_Ioi]
  dsimp [x] at a ⊢
  simpa [a, measureReal_def] using pow_le_pow_left₀ hc.le (h q hq) k

/-- The amplified lower-tail bound transfers to the second input by equality in law. -/
theorem input_small (hd : 1 < (d:ℝ)) (hl : 1/(d:ℝ) < l) (hu : 0 < u) (hu' : u < 1) :
    ∃ c e : ℝ, 0 < c ∧ 0 ≤ e ∧ e < 1/(d:ℝ) ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ q ∈ Set.Icc l u,
      (poisson d).real {w | (inputs d q η).V w ≤ c} ≤ e := by
  obtain ⟨c,e,hc,he,gap,tail⟩ := amplify hd hl hu hu' (sizable hd hl hu hu')
    (uniform_moment hd hl hu 1)
  refine ⟨c,e,hc,he,gap,?_⟩
  have dp := zero_lt_one.trans hd
  have lp := (one_div_pos.mpr dp).trans hl
  filter_upwards [tail,self_mem_nhdsWithin] with η h (hη : 0 < η) q hq
  have S := (root_step d η (stationary_spec dp (lp.trans_le hq.1) hη).1).2
  exact le_trans (le_of_eq (congrArg ENNReal.toReal
    (S.copies.measure_mem_eq (measurableSet_Iic (a := c))).symm)) (h q hq)

end SparseLaw.MessageLaw
