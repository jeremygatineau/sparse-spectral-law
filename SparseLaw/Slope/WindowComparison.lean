module

public import SparseLaw.Slope.LawComparison

@[expose] public section


/-! # Local comparison in every completed norm through degree one -/
open MeasureTheory Set Real Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival.PositiveWindow
open Stationary Stationary.Tree LogInsert LogInsert.Segment PoissonLaw

def lawAt (w : PositiveWindow) (n : ℕ) := centredLaw n w.marks

theorem face_law {w : PositiveWindow} (e : w.val.1 = 1) (n : ℕ) :
    w.lawAt n = Cubic.input n (Cubic.live ⟨w.val.2,w.property.2.1⟩) := by
  rw [lawAt,w.face e,centredLaw,cubicLaw]
  simp only [Measure.map_map measurable_log ENNReal.measurable_toReal]
  rfl

def axial (w : PositiveWindow) : Cubic.Axis := ⟨w.val.2,w.property.2.1⟩
lemma axis_cont : Continuous axial := by unfold axial; fun_prop

theorem law_lipschitz (w : PositiveWindow) (i : w.val.1 = 1) {b : ℝ} (t : 1/3 < b) :
    ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ ∀ᶠ z : PositiveWindow × PositiveWindow in 𝓝 (w,w),
      z.1.val.1 = z.2.val.1 → ∀ n,
        ‖z.2.lawAt n-z.1.lawAt n‖ ≤ C n*(b*|z.2.val.2-z.1.val.2|) := by
  obtain ⟨C,c,h⟩ := PricePair.neighbourhood w.property.2.1 t
  obtain ⟨D,d,l⟩ := Cubic.lipschitz w.axial
  have a : Tendsto (fun z : PositiveWindow × PositiveWindow =>
      (z.1.val.1,z.1.val.2,z.2.val.2)) (𝓝 (w,w)) (𝓝 ((1:ℝ),w.val.2,w.val.2)) := by
    rw [← i]
    exact (show Continuous (fun z : PositiveWindow × PositiveWindow =>
      (z.1.val.1,z.1.val.2,z.2.val.2)) by fun_prop).tendsto (w,w)
  have g := ((axis_cont.comp continuous_fst).tendsto (w,w)).prodMk_nhds
    ((axis_cont.comp continuous_snd).tendsto (w,w))
  refine ⟨fun n => max (C n) (D n),fun n => (c n).trans_le (le_max_left _ _),?_⟩
  filter_upwards [a.eventually h,g.eventually l] with z k m e n
  have p : 0 < b := (by norm_num : (0:ℝ) < 1/3).trans t
  rcases z.1.property.1.eq_or_lt with j|j
  · rw [face_law (e.symm.trans j.symm),face_law j.symm]
    exact (m n).trans (mul_le_mul (le_max_right _ _) (by
      change |z.2.val.2-z.1.val.2|/3 ≤ b*|z.2.val.2-z.1.val.2|
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (by simpa using t.le) (abs_nonneg _))
      (by positivity) ((d n).le.trans (le_max_right _ _)))
  have f := j.trans_eq e
  have y : z.1.d = z.2.d := by unfold PositiveWindow.d; rw [e]
  let B : PricePair := ⟨z.1.d,z.1.pos j,z.1.price j,z.2.price f⟩
  have q : B.coord B.q = z.1.val.2 := z.1.coordinate j
  have r : B.coord B.p = z.2.val.2 := by
    change (1-(z.2.price f:ℝ))/((z.1.d:ℝ)-1) = _
    rw [y,z.2.coordinate f]
  have v := k B (show B.location = (z.1.val.1,z.1.val.2,z.2.val.2) from
    Prod.ext z.1.degree (Prod.ext q r)) n
  have u := v.1.trans v.2
  rw [r,q] at u
  rw [lawAt,lawAt,z.1.above j,z.2.above f]
  have eq : liveLaw (z.2.pos f) (z.2.price f) = liveLaw B.hd B.p := by
    change _ = liveLaw (z.1.pos j) (z.2.price f)
    congr 1
    exact y.symm
  rw [eq]
  exact u.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end SparseLaw.Slope.Survival.PositiveWindow
