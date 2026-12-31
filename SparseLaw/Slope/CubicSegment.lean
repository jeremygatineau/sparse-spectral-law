module

public import SparseLaw.Slope.CubicAdjoint

@[expose] public section


/-! # Exact segment formula for the critical update

In the quadratic equation the derivative averaged over the segment
is its value at the midpoint. All equalities hold in the completed
norm, for any two live input laws with finite first log moments.
-/
open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Cubic
open Slightly Weak
local notation "E" => ENNReal.ofReal

def input (n : ℕ) (μ : Measure ℝ≥0∞) := centre n (μ.map lg)
def between (μ ν : Measure ℝ≥0∞) (t : ℝ) := E (1-t) • μ + E t • ν
def mid (μ ν : Measure ℝ≥0∞) := between μ ν (1/2)

variable (a : ℝ) (n : ℕ) {μ ν κ : Measure ℝ≥0∞}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]

lemma between_prob (μ ν : Measure ℝ≥0∞) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {t : ℝ} (p : t ∈ Icc (0:ℝ) 1) : IsProbabilityMeasure (between μ ν t) := by
  constructor
  simp [between,← ENNReal.ofReal_add (sub_nonneg.mpr p.2) p.1]

instance (μ ν : Measure ℝ≥0∞) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (mid μ ν) := between_prob μ ν (by constructor <;> norm_num)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma between_tame (h : Tame μ) (j : Tame ν) (t : ℝ) : Tame (between μ ν t) :=
  ⟨ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure h.ne _,Measure.ae_smul_measure j.ne _⟩,
   integrable_add_measure.mpr ⟨h.int.smul_measure ENNReal.ofReal_ne_top,
     j.int.smul_measure ENNReal.ofReal_ne_top⟩⟩

lemma bilinear (f : Test) (h : Tame μ) (j : Tame ν) (l : Tame κ)
    {t : ℝ} (p : t ∈ Icc (0:ℝ) 1) :
    bi a f (between μ ν t) κ = (1-t)*bi a f μ κ + t*bi a f ν κ := by
  have i := (sym_int a f h l).smul_measure (ENNReal.ofReal_ne_top (r := 1-t))
  have s := (sym_int a f j l).smul_measure (ENNReal.ofReal_ne_top (r := t))
  rw [bi,between,Measure.add_prod,Measure.prod_smul_left,Measure.prod_smul_left,
    integral_add_measure i s,integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal p.1,ENNReal.toReal_ofReal (sub_nonneg.mpr p.2)]
  rfl

variable {n}

omit [IsProbabilityMeasure μ] in
lemma map_moment (h : Integrable lg μ) : Integrable (fun x => x) (μ.map lg) :=
  (integrable_map_measure measurable_id.aestronglyMeasurable lg_meas.aemeasurable).mpr h

lemma output_eval (h : Tame μ) (f : UnitTest n) :
    eval f (input n (output a μ)) = bi a f.k.val μ μ := by
  have i : Integrable (fun x => x) ((output a μ).map lg) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable lg_meas.aemeasurable).mpr
      (output_moment a h)
  rw [input,centred i,integral_map lg_meas.aemeasurable (anti_cont _).aestronglyMeasurable,
    diagonal a _ h]

lemma direction (h : Tame μ) (j : Tame ν) (l : Tame κ) (f : UnitTest n) :
    eval f (((data a ν).transport n).adjoint (input n μ-input n κ)) =
      2*(bi a f.k.val μ ν - bi a f.k.val κ ν) := by
  rw [input,input,Branch.Acts.difference _ (map_moment h.int) (map_moment l.int),
    integral_map lg_meas.aemeasurable (anti_cont _).aestronglyMeasurable,
    integral_map lg_meas.aemeasurable (anti_cont _).aestronglyMeasurable]
  exact adjoint a f.k h j l

theorem secant (n : ℕ) (h : Tame μ) (j : Tame ν) :
    input n (output a ν) - input n (output a μ) =
      ((data a (mid μ ν)).transport n).adjoint (input n ν-input n μ) := by
  apply Weak.ext
  intro f
  have l : Tame (mid μ ν) := between_tame h j _
  rw [map_sub,output_eval a j,output_eval a h,direction a j l h,
    exchange a _ ν (mid μ ν),exchange a _ μ (mid μ ν),mid,
    bilinear a _ h j j (by constructor <;> norm_num),
    bilinear a _ h j h (by constructor <;> norm_num),exchange a _ μ ν]
  ring

end SparseLaw.Slope.LogInsert.Cubic
