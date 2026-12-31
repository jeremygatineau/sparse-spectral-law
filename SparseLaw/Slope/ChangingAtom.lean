module

public import SparseLaw.Slope.InteriorC1
public import SparseLaw.Slope.MovingLaws

@[expose] public section


/-! # Changing the survival mass and translating the live logs

For tests bounded by K, a change of active probability by h costs at
most 2Kh. Translating all live log marks by t costs at most K|t|.
-/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
open PoissonLaw Survival
variable {r s ε : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (hs : s ∈ Ioc (0:ℝ) 1)

def translate (ν : ProbabilityMeasure ℝ) (t : ℝ) : ProbabilityMeasure ℝ :=
  ν.map (fun u => u-t)

lemma change_mass (ν : ProbabilityMeasure ℝ) :
    Close (full hr ν).law (full hs ν).law (2*|r-s|) := by
  intro K k f m b _
  rw [expectation hr ν m b,expectation hs ν m b]
  let A := ∫ x, f (exp x) ∂(ν : Measure ℝ)
  have l : ‖A‖ ≤ K :=
    (norm_integral_le_of_norm_le_const (C := K) (.of_forall fun _ => b _ (exp_pos _).le)).trans_eq (by simp)
  change |(1-r)*f 0 + r*A-((1-s)*f 0+s*A)| ≤ _
  rw [show (1-r)*f 0+r*A-((1-s)*f 0+s*A) = (A-f 0)*(r-s) by ring,abs_mul]
  exact (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add l (b 0 le_rfl)))
    (abs_nonneg _)).trans_eq (by ring)

lemma change_logs (ν : ProbabilityMeasure ℝ) (t : ℝ) :
    Close (full hs (translate ν t)).law (full hs ν).law |t| := by
  intro K k f m b l
  rw [expectation hs _ m b,expectation hs _ m b,add_sub_add_left_eq_sub,← mul_sub,
    abs_mul,abs_of_pos hs.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans ?_
  have i (g : ℝ → ℝ) (j : Measurable g) :
      Integrable (fun u => f (exp (g u))) (ν : Measure ℝ) :=
    .of_bound (m.comp (measurable_exp.comp j)).aestronglyMeasurable K
      (.of_forall fun _ => b _ (exp_pos _).le)
  rw [translate,ProbabilityMeasure.toMeasure_map,integral_map (by fun_prop)
    (show Measurable (fun x => f (exp x)) from m.comp measurable_exp).aestronglyMeasurable,
    ← integral_sub (i (fun u => u-t) (by fun_prop)) (show Integrable (fun u => f (exp u)) (ν : Measure ℝ) from i id measurable_id),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := K*|t|) ?_).trans_eq (by simp)
  exact .of_forall fun u => l _ (abs_nonneg _) _ _ (Rel.exp_pair (by simp))

lemma Close.trans {μ ν σ : Measure ℝ} {ε δ : ℝ} (h : Close μ ν ε) (j : Close ν σ δ) :
    Close μ σ (ε+δ) := by
  intro K k f m b l
  rw [mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add (h k _ m b l) (j k _ m b l))

lemma Close.mono {μ ν : Measure ℝ} {ε δ : ℝ} (h : Close μ ν ε) (j : ε ≤ δ) : Close μ ν δ :=
  fun {_} k _ m b l => (h k _ m b l).trans (mul_le_mul_of_nonneg_left j k)

theorem retuned {ν : ProbabilityMeasure ℝ} {μ : Measure ℝ} (t : ℝ)
    (h : Close (full hs ν).law μ ε) :
    Close (full hr (translate ν t)).law μ (2*|r-s| + |t| + ε) :=
  Close.trans (Close.trans (change_mass hr hs _) (change_logs hs ν t)) h

end SparseLaw.Slope.LogInsert
