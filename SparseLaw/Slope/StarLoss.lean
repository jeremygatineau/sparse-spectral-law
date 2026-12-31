module

public import SparseLaw.Slope.StarProducts
public import SparseLaw.Slope.StrongTriple

@[expose] public section


/-! # Lower semicontinuity of the star comparison

Use the full three-coordinate cost at interior rows and zero elsewhere.
Its strict positive superlevel sets are open. Integration over levels
and Fatou thus pass the comparison bound to a weak limit.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.StarBound
open Flow Stars Shared

lemma lower_integral {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] {ν : ProbabilityMeasure X} {μ : ℕ → ProbabilityMeasure X}
    (L : Tendsto μ atTop (𝓝 ν)) {f : X → ℝ} (m : Measurable f) (h : ∀ z, 0 ≤ f z)
    (c : ∀ t, IsOpen {z | t < f z}) :
    (∫⁻ z, ENNReal.ofReal (f z) ∂(ν : Measure X)) ≤
      liminf (fun n => ∫⁻ z, ENNReal.ofReal (f z) ∂(μ n : Measure X)) atTop := by
  simp_rw [lintegral_eq_lintegral_meas_lt _ (.of_forall h) m.aemeasurable]
  refine le_trans (lintegral_mono (fun t => ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    L (c t))) ?_
  exact lintegral_liminf_le fun _ => Antitone.measurable
    (fun _ _ h => measure_mono fun _ u => lt_of_le_of_lt h u)

lemma slope_cont {p : ℝ} (a : 0 < p) (b : p < 1) : ContinuousAt Slightly.slope p := by
  have u := sub_pos.mpr b
  unfold Slightly.slope
  fun_prop (disch := positivity)

lemma cost_cont {x y : Tri} (h : Inside x) (k : Inside y) :
    ContinuousAt (fun z : Tri × Tri => triCost z.1 z.2) (x,y) := by
  have c (z : Tri) (i : Inside z) :
      ContinuousAt Slightly.slope z.1 ∧ ContinuousAt Slightly.slope z.2 ∧
        ContinuousAt Slightly.slope (Flow.rest z) := by
    obtain ⟨a,b,l⟩ := i
    unfold Flow.rest at *
    exact ⟨slope_cont a (by linarith),slope_cont b (by linarith),slope_cont l (by linarith)⟩
  have u := c x h
  have v := c y k
  have g {f r : Tri × Tri → ℝ} (m : Continuous f) (n : Continuous r)
      (i : ContinuousAt Slightly.slope (f (x,y))) (j : ContinuousAt Slightly.slope (r (x,y))) :
      ContinuousAt (fun z => gradCost (f z) (r z)) (x,y) :=
    (m.continuousAt.sub n.continuousAt).mul ((i.comp m.continuousAt).sub (j.comp n.continuousAt))
  have a : Continuous (Flow.rest : Tri → ℝ) := by unfold Flow.rest; fun_prop
  exact ((g continuous_fst.fst continuous_snd.fst u.1 v.1).add
    (g continuous_fst.snd continuous_snd.snd u.2.1 v.2.1)).add
    (g (a.comp continuous_fst) (a.comp continuous_snd) u.2.2 v.2.2)

lemma inside_open : IsOpen {x : Tri | Inside x} :=
  (isOpen_lt (show Continuous (fun _ : Tri => (0:ℝ)) from continuous_const) continuous_fst).inter
    ((isOpen_lt (show Continuous (fun _ : Tri => (0:ℝ)) from continuous_const) continuous_snd).inter
      (isOpen_lt (show Continuous (fun _ : Tri => (0:ℝ)) from continuous_const) (show Continuous (Flow.rest : Tri → ℝ) by unfold Flow.rest; fun_prop)))

def loss (z : Tri × Tri) : ℝ := by
  classical exact if Inside z.1 ∧ Inside z.2 then triCost z.1 z.2 else 0

lemma loss_eq {x y : Tri} (a : Inside x) (b : Inside y) :
    loss (x,y) = triCost x y := by simp [loss,a,b]

lemma loss_nn (z : Tri × Tri) : 0 ≤ loss z := by
  unfold loss
  split
  · rename_i h; exact tri_nn h.1 h.2
  exact le_rfl

lemma loss_open (t : ℝ) : IsOpen {z | t < loss z} := by
  rcases lt_or_ge t 0 with h|h
  · rw [show {z | t < loss z} = univ from eq_univ_of_forall fun _ => h.trans_le (loss_nn _)]
    exact isOpen_univ
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro ⟨x,y⟩ (w : t < loss (x,y))
  have a : Inside x ∧ Inside y := by
    by_contra u
    exact h.not_gt (by simpa [loss,u] using w)
  rw [loss_eq a.1 a.2] at w
  have A := (cost_cont a.1 a.2).eventually (lt_mem_nhds w)
  filter_upwards [A,(inside_open.prod inside_open).mem_nhds a] with z k j
  exact (show t < loss z by rw [show loss z = _ from loss_eq j.1 j.2]; exact k)

abbrev Mark := Marks (Fin 2)
abbrev Data := ℝ × Triple Mark
def rowAt (d : ℝ) (q : Fin 2 → Price) (i : Fin 2) (z : Data) :=
  shortRow d (q i) (max 0 z.1) (max 0 (z.2.2 i)) (max 0 (z.2.1.1 i)) (max 0 (z.2.1.2 i))

def rows (d : ℝ) (q : Fin 2 → Price) (z : Data) := (rowAt d q 0 z,rowAt d q 1 z)
def cost (d : ℝ) (q : Fin 2 → Price) (z : Data) := loss (rows d q z)

variable {d : ℝ} (hd : 0 < d) (q : Fin 2 → Price)
include hd

lemma rows_cont : Continuous (rows d q) := by
  have C (i : Fin 2) : Continuous (rowAt d q i) := by
    have a := (q i).2.1
    unfold rowAt shortRow row incoming
    dsimp
    fun_prop (disch := intros; positivity)
  exact (C _).prodMk (C _)

lemma cost_meas : Measurable (cost d q) := by
  have m : Measurable loss := measurable_of_Ioi fun t => (loss_open t).measurableSet
  exact m.comp (rows_cont hd q).measurable

lemma cost_open (t : ℝ) : IsOpen {z | t < cost d q z} :=
  (loss_open t).preimage (rows_cont hd q)

end SparseLaw.Slope.Survival.StarBound
