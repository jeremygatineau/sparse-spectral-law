module

public import SparseLaw.Slope.CubicIsolation
public import SparseLaw.Slope.WindowLogs

@[expose] public section


/-! # A common local Lipschitz estimate for the critical log law -/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Cubic
open Slightly Survival

abbrev Axis := ↥(Ioi (0:ℝ))
def live (x : Axis) := fix (x.val-1)
instance (x : Axis) : IsProbabilityMeasure (live x) := (fix_fixed x.property).prob

lemma logs : Continuous (fun x : Axis => logLaw (mark (live x))) := by
  let w := fun x : Axis => (⟨(1,x.val),le_rfl,x.property,by simp⟩ : PositiveWindow)
  have c : Continuous w := by unfold w; fun_prop
  have e (x : Axis) : PositiveWindow.marks (w x) = mark (live x) := PositiveWindow.face (w := w x) rfl
  simpa only [Function.comp_def,e] using PositiveWindow.continuous_logs.comp c

lemma midpoint_logs (x : Axis) :
    Tendsto (fun z : Axis × Axis => logLaw (mark (mid (live z.1) (live z.2))))
      (𝓝 (x,x)) (𝓝 (logLaw (mark (live x)))) := by
  simp_rw [midpoint_log]
  have l := (logs.comp continuous_fst).tendsto (x,x)
  have r := (logs.comp continuous_snd).tendsto (x,x)
  have h := (half_limit (logLaw (mark (live x)))).comp (l.prodMk_nhds r)
  simpa only [Function.comp_def] using h

theorem lipschitz (x : Axis) :
    ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ ∀ᶠ z : Axis × Axis in 𝓝 (x,x),
      ∀ n, ‖input n (live z.2)-input n (live z.1)‖ ≤ C n*(|z.2.val-z.1.val|/3) := by
  obtain ⟨C,p,h⟩ := nearby_dual (ν := live x) (fix_fixed (show 0 < x.val from x.property))
  have q := ((continuous_subtype_val.comp continuous_snd).tendsto (x,x)).sub_const 1
  refine ⟨C,p,?_⟩
  filter_upwards [(q.prodMk_nhds (midpoint_logs x)).eventually h] with z j n
  have u : Fixed (z.1.val-1) (live z.1) := fix_fixed z.1.property
  have v : Fixed (z.2.val-1) (live z.2) := fix_fixed z.2.property
  have m : ∀ᵐ y ∂(mark (mid (live z.1) (live z.2))).law, 0 < y :=
    (ae_map_iff ENNReal.measurable_toReal.aemeasurable measurableSet_Ioi).mpr
      ((between_tame u.tame v.tame (1/2)).ne.mono fun _ r => ENNReal.toReal_pos r.1 r.2)
  simpa only [sub_sub_sub_cancel_right] using log_comparison (p n) u v (j _ m rfl)

end SparseLaw.Slope.LogInsert.Cubic
