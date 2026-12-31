module

public import SparseLaw.Slightly.Bounds
public import SparseLaw.Tree.Realization
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Continuity in the radius at fixed regularization

At fixed d and η > 0 the mean of X/(X+t) is a continuous function of q > 0 (`sti_cont`). On the Poisson tree
the message is the limit of an increasing and of a decreasing sequence of iterates. Each iterate depends on
finitely many vertices and is continuous in q. So the mean is both lower and upper semicontinuous. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly
open Stationary Stationary.Tree

variable {d : ℝ≥0} {q η t : ℝ}

private lemma input_cont {Ω : Type} (T : LogRatio.Tree Ω) {f : ℝ → Ω → ℝ} {A : Set ℝ} (h : ∀ w,
    ContinuousOn (fun q => f q w) A)
    (d η : ℝ) (s : Bool) (w : Ω) : ContinuousOn (fun q => branchInput T d η s (f q) w) A := by
  intro q hq
  exact tendsto_const_nhds.add ((tendsto_finsetSum _ fun i _ => h (T.child w s i) q hq).div_const d)

/-- An iterate is continuous in q. -/
private lemma iter_cont (hd : 0 < (d:ℝ)) (he : 0 < η) (n : ℕ) (s : Bool) (w : Env) :
    ContinuousOn (fun q => iter offspring d q η n s w) (Ioi 0) := by
  induction n generalizing s w with
  | zero => exact continuousOn_const
  | succ n ih =>
    have b (s s' : Bool) := input_cont offspring (ih s) d η s' w
    refine (b s true).div (continuousOn_id.add ((b (!s) false).mul (b s true))) fun q hq => ?_
    have hq : 0 < q := hq
    have p (s s' : Bool) :=
        he.trans_le (le_branchInput (T := offspring) (η := η) hd
          (iter_bounds (T := offspring) hd hq he n s).1 s' w)
    exact (add_pos hq (mul_pos (p _ _) (p _ _))).ne'

/-- The mean of X/(X+t) on the tree. -/
def treeSti (d : ℝ≥0) (η t q : ℝ) : ℝ := sti (poisson d) ((inputs d q η).X q) t

/-- The mean of X/(X+t) for an iterate. -/
private def approx (d : ℝ≥0) (η t : ℝ) (n : ℕ) (s : Bool) (q : ℝ) : ℝ :=
    sti (poisson d) (iter offspring d q η n s) t

/-- The mean does not depend on the realization. -/
lemma sti_tree {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : Inputs Ω}
    (h : Law μ d q η p)
    (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) : sti μ (p.X q) t = treeSti d η t q := by
  have h' := inputs_law hd hq he
  have m : Measurable fun x : ℝ => x/(x+t) := by fun_prop
  rw [treeSti, sti, sti,
      ← integral_map (f := fun x => x/(x+t)) (h.children 0).aemeasurable_snd m.aestronglyMeasurable,
    ← integral_map (f := fun x => x/(x+t)) (h'.children 0).aemeasurable_snd m.aestronglyMeasurable,
    Fixed.unique hd hq he h.fixed h'.fixed]

private lemma approx_cont (hd : 0 < (d:ℝ)) (he : 0 < η) (ht : 0 < t) (n : ℕ) (s : Bool) :
    ContinuousOn (approx d η t n s) (Ioi 0) := by
  intro q hq
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (.of_forall fun r => ?_) ?_
      (integrable_const 1)
    (.of_forall fun w => ?_)
  · exact ((measurable_iter d η r n s).div ((measurable_iter d η r n s).add_const t)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    refine .of_forall fun w => ?_
    have := (iter_bounds (T := offspring) hd hr he n s).1 w
    simp only [Pi.zero_apply] at this
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  · have c := iter_cont hd he n s w q hq
    have := (iter_bounds (T := offspring) hd hq he n s).1 w
    simp only [Pi.zero_apply] at this
    exact c.div (c.add_const t) (by positivity)

private lemma approx_lim (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) (ht : 0 < t) (s : Bool) :
    Tendsto (fun n => approx d η t n s q) atTop (𝓝 (treeSti d η t q)) := by
  obtain ⟨x, mx, F, e, lim⟩ := common_limit hd hq he
  have x0 := ae_of_ae_map mx.aemeasurable F.nonneg
  have m : Measurable fun x : ℝ => x/(x+t) := by fun_prop
  have h' := inputs_law hd hq he
  have E : treeSti d η t q = ∫ w, x w/(x w+t) ∂poisson d := by
    rw [treeSti, sti, ← integral_map (f := fun x => x/(x+t)) (h'.children 0).aemeasurable_snd
      m.aestronglyMeasurable,
      ← integral_map (f := fun x => x/(x+t)) mx.aemeasurable m.aestronglyMeasurable,
      Fixed.unique hd hq he h'.fixed F]
  rw [E]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const 1)
      (fun n => .of_forall fun w => ?_) ?_
  · exact ((measurable_iter d η q n s).div ((measurable_iter d η q n s).add_const t)).aestronglyMeasurable
  · have := (iter_bounds (T := offspring) hd hq he n s).1 w
    simp only [Pi.zero_apply] at this
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  · filter_upwards [lim, x0] with w h h0
    exact (h s).div ((h s).add_const t) (by positivity)

/-- The mean lies between those of the iterates. -/
private lemma approx_mem (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η) (ht : 0 < t) (n : ℕ) :
    approx d η t n false q ≤ treeSti d η t q ∧ treeSti d η t q ≤ approx d η t n true q := by
  have N := nested (T := offspring) hd hq he
  have B := iter_bounds (T := offspring) hd hq he
  have i n s : Integrable (fun w => iter offspring d q η n s w/(iter offspring d q η n s w + t))
      (poisson d) :=
    sti_int (measurable_iter d η q n s).aemeasurable (.of_forall fun w => (B n s).1 w) ht
  have mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : a/(a+t) ≤ b/(b+t) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
  constructor
  · exact (monotone_nat_of_le_succ (f := fun n => approx d η t n false q) fun n =>
      integral_mono (i _ _) (i _ _) fun w => mono ((B n false).1 w)
          ((N n).1 w)).ge_of_tendsto (approx_lim hd hq he ht false) n
  · exact (antitone_nat_of_succ_le (f := fun n => approx d η t n true q) fun n =>
      integral_mono (i _ _) (i _ _) fun w => mono ((B (n+1) true).1 w)
          ((N n).2.2 w)).le_of_tendsto (approx_lim hd hq he ht true) n

/-- **The mean of X/(X+t) is continuous in q.** -/
theorem sti_cont (hd : 0 < (d:ℝ)) (he : 0 < η) (ht : 0 < t) : ContinuousOn (treeSti d η t) (Ioi 0) := by
  intro q hq
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨n, hn⟩ := ((approx_lim hd hq he ht false).eventually (lt_mem_nhds ha)).exists
    filter_upwards [(approx_cont hd he ht n false q hq).eventually (lt_mem_nhds hn),
        self_mem_nhdsWithin] with r h hr
    exact h.trans_le (approx_mem hd hr he ht n).1
  · obtain ⟨n, hn⟩ := ((approx_lim hd hq he ht true).eventually (gt_mem_nhds ha)).exists
    filter_upwards [(approx_cont hd he ht n true q hq).eventually (gt_mem_nhds hn),
        self_mem_nhdsWithin] with r h hr
    exact (approx_mem hd hr he ht n).2.trans_lt h

end SparseLaw.Slightly
