module

public import SparseLaw.Slope.PoissonReadZero
public import SparseLaw.Slope.PoissonFamilies

@[expose] public section


/-! # Full pair decomposition into empty numerator, singleton and retained terms -/
open MeasureTheory Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open PoissonLaw Survival Inward
local notation "E" => ENNReal.ofReal
variable (L : Lists)

def sole := L.z.law.map (fun x : ℝ => (x/L.d,(0:ℝ)))
lemma input_decomposition :
    L.inputs = E (1-L.s) • Measure.dirac 0 + E L.s • L.positive.law := by
  rw [← show (mixture L.d 0 L.withZero).law = L.inputs from L.split.thin _ _]
  exact L.positive_split.law

lemma pair_decomposition :
    L.pair = E (1-L.s) • L.inputs.map (fun x => ((0:ℝ),x)) +
      (E (L.s*L.r) • L.sole + L.kept) := by
  have e : L.inputs = E (1-L.s) • Measure.dirac 0 + tail L.intensity L.d L.z 1 := by
    rw [inputs,input_split,intensity]
    congr 3
    rw [NNReal.coe_mul,Real.coe_toNNReal _ L.hs.le,L.chi]
  have t : IsFiniteMeasure (tail L.intensity L.d L.z 1) := by
    rw [intensity,(L.split.positive_inputs L.dp L.surv).choose_spec.2]
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  have g : E (1-L.s) * E (exp (-L.intensity)*(L.intensity:ℝ)) = E (L.s*L.r) := by
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr L.sl),intensity,NNReal.coe_mul,
      Real.coe_toNNReal _ L.hs.le,L.chi,r,Slightly.skipProb]
    congr 1
    ring
  unfold pair
  conv_lhs => lhs; rw [e]
  rw [Measure.add_prod,Measure.prod_smul_left,Measure.dirac_prod]
  congr 1
  rw [L.input_decomposition,Measure.prod_add,Measure.prod_smul_right,Measure.prod_smul_right,
    Measure.prod_dirac,kept,← add_assoc]
  congr 1
  rw [tail_succ,block_one,Measure.map_add _ _ (by fun_prop),Measure.map_smul _ (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop),smul_add,smul_smul,g]
  rfl

lemma kept_le : L.kept ≤ L.pair := by
  rw [L.pair_decomposition]
  exact le_add_of_nonneg_of_le bot_le (le_add_of_nonneg_left bot_le)

lemma kept_logs (h : Integrable log L.z.law) :
    Integrable (fun z => log z.1) L.kept ∧ Integrable (fun z => log z.2) L.kept := by
  have j : Integrable log L.inputs := compound_log _ _ (L.live.mono fun _ t => t.le) h
  exact ⟨(j.comp_fst L.inputs).mono_measure L.kept_le,(j.comp_snd L.inputs).mono_measure L.kept_le⟩

end SparseLaw.Slope.LogInsert.Lists
