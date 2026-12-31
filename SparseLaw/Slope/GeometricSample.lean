module

public import SparseLaw.Slope.CubicNearby

@[expose] public section


/-! # An exponential construction of the geometric length

For a mean-one exponential S and 0 < r < 1, use the integer part
of S/(−log r). This couples the whole approach to the critical face
without a quantile theorem.
-/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
open Slightly PoissonLaw
namespace Length

def index (r s : ℝ) := ⌊s/(-log r)⌋₊
lemma mi (r : ℝ) : Measurable (index r) := (show Monotone (Nat.floor : ℝ → ℕ) from fun _ _ h => Nat.floor_mono h).measurable.comp
  (by fun_prop : Measurable (fun s => s/(-log r)))
def factor (r t s : ℝ) := t⁻¹ ^ index r s
lemma mf (r t : ℝ) : Measurable (factor r t) := by
  exact (measurable_of_countable (fun n : ℕ => t⁻¹ ^ n)).comp (mi r)
def law (r t : ℝ) : RealLaw :=
  ⟨expo.map (factor r t),(Measure.isProbabilityMeasure_map_iff (mf r t).aemeasurable).mpr inferInstance⟩
lemma pos (r : ℝ) {t : ℝ} (p : 0 < t) : ∀ᵐ y ∂(law r t).law, 0 < y :=
  (ae_map_iff (mf r t).aemeasurable measurableSet_Ioi).mpr
    (.of_forall fun _ => pow_pos (inv_pos.mpr p) _)

lemma tail {v : ℝ} (p : 0 ≤ v) : expo (Ici v) = ENNReal.ofReal (exp (-v)) := by
  have h : Ici v ∩ Ioi (0:ℝ) =ᵐ[volume] Ioi v := by
    filter_upwards [Ioi_ae_eq_Ici (a := v) (μ := volume)] with s e
    rw [mem_inter_iff,← e]
    exact and_iff_left_of_imp fun h => p.trans_lt h
  rw [expo,withDensity_apply _ measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
    Measure.restrict_congr_set h,← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi v)
      (.of_forall fun _ => (exp_pos _).le),integral_exp_neg_Ioi]

variable {r : ℝ} (p : 0 < r) (l : r < 1)
include p l

lemma survival (n : ℕ) : expo {s | n ≤ index r s} = (ENNReal.ofReal r)^n := by
  have q := neg_pos.mpr (Real.log_neg p l)
  have h : {s | n ≤ index r s} =ᵐ[expo] Ici (n*(-log r)) := by
    filter_upwards [expo_pos] with s hs
    simp only [index,Nat.le_floor_iff (div_pos hs q).le,le_div_iff₀ q,mem_Ici]
  rw [measure_congr h,tail (by positivity),mul_neg,neg_neg,Real.exp_nat_mul,
    Real.exp_log p,ENNReal.ofReal_pow p.le]

theorem geometric (n : ℕ) :
    expo.map (index r) {n} = (ENNReal.ofReal r)^n * ENNReal.ofReal (1-r) := by
  let E := fun k : ℕ => {s | k ≤ index r s}
  have h : index r ⁻¹' {n} = E n \ E (n+1) := by
    ext s
    change index r s = n ↔ n ≤ index r s ∧ ¬ n+1 ≤ index r s
    omega
  have m : MeasurableSet (E (n+1)) := measurableSet_le measurable_const (mi r)
  rw [Measure.map_apply (mi _) (measurableSet_singleton n),h,measure_sdiff
    (show E (n+1) ⊆ E n from fun s hs => Nat.le_trans (Nat.le_succ _) hs) m.nullMeasurableSet
    (measure_ne_top _ _),show expo (E n) = _ from survival p l n,
    show expo (E (n+1)) = _ from survival p l (n+1),pow_succ,
    ENNReal.ofReal_sub _ p.le,ENNReal.ofReal_one,ENNReal.mul_sub (by finiteness),mul_one]

theorem distribution (t : ℝ) :
    (law r t).law = Measure.sum fun n : ℕ =>
      ((ENNReal.ofReal r)^n * ENNReal.ofReal (1-r)) • Measure.dirac (t⁻¹ ^ n) := by
  let f := fun n : ℕ => t⁻¹ ^ n
  have m : Measurable f := measurable_of_countable _
  change expo.map (f ∘ index r) = _
  rw [← Measure.map_map m (mi r),← Measure.sum_smul_dirac (expo.map (index r)),
    Measure.map_sum m.aemeasurable]
  congr 1
  funext n
  rw [Measure.map_smul _ m.aemeasurable,Measure.map_dirac' m,geometric p l]

end Length
end SparseLaw.Slope.LogInsert
