module

public import SparseLaw.Slope.MixedRadial
public import SparseLaw.Slope.Segments

@[expose] public section


/-! # Probability inputs with finite log moment for signed insertions -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Weak

structure LogProb where
  law : Measure ℝ
  prob : IsProbabilityMeasure law
  moment : Integrable (fun x => x) law

attribute [instance] LogProb.prob

namespace LogProb
variable (P Q : LogProb)

def pair : LogPair := ⟨P.law,Q.law,P.prob,Q.prob,P.moment,Q.moment⟩

def clip (t : ℝ) : UnitSeg :=
  ⟨max 0 (min 1 t),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

def blend (t : ℝ) : LogProb :=
  let m := LogInsert.blend ⟨P.law,P.prob⟩ ⟨Q.law,Q.prob⟩ (clip t)
  ⟨m.law,m.prob,integrable_add_measure.mpr
    ⟨P.moment.smul_measure ENNReal.ofReal_ne_top,Q.moment.smul_measure ENNReal.ofReal_ne_top⟩⟩

lemma blend_law {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) :
    (P.blend Q t).law = ENNReal.ofReal (1-t) • P.law + ENNReal.ofReal t • Q.law := by
  simp [blend,LogInsert.blend,clip,min_eq_right h.2,max_eq_right h.1]

end LogProb
end SparseLaw.Slope.LogInsert.Weak
