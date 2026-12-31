module

public import SparseLaw.Slope.CornerGap
public import SparseLaw.EdgeLaw.Main

@[expose] public section


/-! # Scaling a surviving message to conditional mean one -/
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner
open Stationary Stationary.Tree PoissonLaw AmplitudeEdge EdgeLaw

lemma same_law {a b : RealLaw} (h : a.law = b.law) : a = b := by
  cases a; cases b
  simp only at h
  cases h
  rfl

def rescale (m : ℝ) (a : RealLaw) : RealLaw :=
  ⟨a.law.map (fun x => x/m),(Measure.isProbabilityMeasure_map_iff
    (by fun_prop : Measurable fun x : ℝ => x/m).aemeasurable).mpr inferInstance⟩

lemma rescale_input (m : ℝ) {d : ℝ≥0} (h : 0 < (d:ℝ)) (a : RealLaw) :
    (mixture d 0 (rescale m a)).law = (rescale m (mixture d 0 a)).law := by
  obtain ⟨Y,R⟩ := exists_on_tree h a.law
  have M : Realizes d (rescale m a) (fun w => Y w / m) := by
    refine ⟨R.measurable.div_const _,?_⟩
    change _ = a.law.map _
    rw [← R.map_eq,Measure.map_map (by fun_prop) R.measurable]
    rfl
  have U := Realizes.input (a := a) R 0 true
  rw [← (Realizes.input M 0 true).map_eq]
  change _ = (mixture d 0 a).law.map (fun y => y/m)
  rw [← U.map_eq,Measure.map_map (by fun_prop) U.measurable]
  congr 1
  funext w
  simp only [zero_add,Function.comp_apply,div_eq_inv_mul,side_mul]

lemma rescale_split {s m : ℝ} {a z : RealLaw} (p : 0 < m) (h : Split s a z) :
    Split s (rescale m a) (rescale m z) := by
  have r : Measurable (fun y : ℝ => y/m) := by fun_prop
  refine ⟨h.pos,h.le, (ae_map_iff r.aemeasurable measurableSet_Ioi).mpr
    (h.active.mono fun _ k => div_pos k p),?_⟩
  simp only [rescale,h.law,Measure.map_add _ _ r,Measure.map_smul _ r.aemeasurable,
    Measure.map_dirac' r,zero_div]

lemma rescale_moments {a : RealLaw} (h : AllMoments a) (m : ℝ) : AllMoments (rescale m a) := by
  intro k
  change Integrable _ (a.law.map (fun x => x / m))
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def,div_pow] using (h k).div_const (m^k)

lemma split_moments {a z : RealLaw} {s : ℝ} (H : Split s a z) (h : AllMoments a) :
    AllMoments z := by
  intro k
  have l := h k
  rw [H.law,integrable_add_measure] at l
  exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr H.pos).ne'
    ENNReal.ofReal_ne_top).mp l.2

lemma split_moment {a z : RealLaw} {s : ℝ} (H : Split s a z) (h : AllMoments a)
    {k : ℕ} (j : k ≠ 0) : moment a k = s * moment z k := by
  have l := h k
  rw [H.law,integrable_add_measure] at l
  rw [moment,H.law,integral_add_measure l.1 l.2,integral_smul_measure,integral_smul_measure,
    integral_dirac,zero_pow j,smul_zero,zero_add,ENNReal.toReal_ofReal H.pos.le,smul_eq_mul]
  rfl

namespace Trial
variable {d : ℝ≥0} {D : ℝ} (T : Trial d D)
def μ := moment (liveLaw T.hd T.q) 1
def δ := T.μ^2
def X := rescale T.μ (law T.hd T.q)
def Z := rescale T.μ (liveLaw T.hd T.q)
def U := mixture d 0 T.X
def V := rescale T.μ (numerator T.hd T.q)

lemma raw_finite : AllMoments (law T.hd T.q) := finite _ _ T.high
lemma live_finite : AllMoments (liveLaw T.hd T.q) :=
  split_moments (live_spec _ _) T.raw_finite

lemma pos : 0 < T.μ := by
  rw [μ,one]
  have i : Integrable id (liveLaw T.hd T.q).law := by simpa using! T.live_finite 1
  have h := (live_spec T.hd T.q).active
  refine (integral_pos_iff_support_of_nonneg_ae (h.mono fun _ e => e.le) i).mpr ?_
  exact lt_of_lt_of_le (by simp : (0:ℝ≥0∞) < (liveLaw T.hd T.q).law univ)
    (measure_mono_ae (h.mono fun _ e _ => e.ne'))

lemma xp : Split (s d) T.X T.Z := rescale_split T.pos (live_spec _ _)
lemma up : Split (s d) T.U T.V := by
  unfold U X
  rw [show mixture d 0 (rescale T.μ (law T.hd T.q)) =
      rescale T.μ (inputs T.hd T.q) from by
    have e := rescale_input T.μ T.dp (law T.hd T.q)
    exact same_law e]
  exact rescale_split T.pos (num_split _ _)

lemma xm : AllMoments T.X := rescale_moments T.raw_finite _
lemma um : AllMoments T.U := input_moments T.dp T.xm
lemma zm : AllMoments T.Z := split_moments T.xp T.xm
lemma vm : AllMoments T.V := split_moments T.up T.um

lemma unit : moment T.Z 1 = 1 := by
  rw [one]
  change (∫ x, x ∂(liveLaw T.hd T.q).law.map (fun x => x/T.μ)) = _
  rw [integral_map (by fun_prop) (by fun_prop),integral_div,← one]
  exact div_self T.pos.ne'

lemma input_unit : moment T.V 1 = 1 := by
  have l : moment T.U 1 = moment T.X 1 := input_mean T.dp T.xm
  rw [split_moment T.up T.um one_ne_zero,split_moment T.xp T.xm one_ne_zero,T.unit] at l
  exact mul_left_cancel₀ (sp T.hd).ne' l

lemma normalized : (∀ᵐ x ∂T.X.law, 0 ≤ x) ∧
    (T.U.law.prod T.U.law).map (PoissonLaw.update T.q T.δ) = T.X.law := by
  apply (fixed_iff (q := (T.q:ℝ)) T.dp T.pos T.X).mp
  have e : T.X.law.map (T.μ * ·) = (law T.hd T.q).law := by
    change ((law T.hd T.q).law.map (fun x => x/T.μ)).map (T.μ * ·) = _
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    exact (Measure.map_congr (g := id) (.of_forall fun _ => mul_div_cancel₀ _ T.pos.ne')).trans
      Measure.map_id
  rw [e]
  exact (spec T.hd T.q).1.1

end Trial
end SparseLaw.Slope.Survival.Corner
