module

public import SparseLaw.Slope.PoissonContrast

@[expose] public section


/-! # Affinity for the normalized log and radial readings -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open Weak Inward Slightly
variable (L : Lists) {B q x : ℝ} {k n : ℕ}

lemma residual_logs (P : LogProb) (m : ℕ) :
    Integrable (fun z => log z.1) ((L.atLaw P).residual m) ∧
    Integrable (fun z => log z.2) ((L.atLaw P).residual m) := by
  let T := L.atLaw P
  have j : Integrable log T.inputs := Survival.compound_log _ _ (T.live.mono fun _ v => v.le) P.logs
  exact ⟨(j.comp_fst T.inputs).mono_measure (T.residual_le _),
    (j.comp_snd T.inputs).mono_measure (T.residual_le _)⟩

lemma log_contrast (f : UnitTest n) (b : 0 < B) (p : 0 < q) (a : Inward.interior L.d B q x)
    (P : LogProb) (ps : List LogPair) (t : k+2*ps.length+2 ≤ n+2) (i : Bool) :
    Contrast (fun Q => choices (ps.map (fun u => (u,0))) (fun w =>
      ∫ z, averageRead f ((i,Q,0)::w) L.d L.r k x z ∂(L.atLaw P).residual (ps.length+1))) := by
  apply Contrast.sum
  intro w e
  have l (Q : LogPair) : k+ranks (positions ((i,Q,0)::w)) ≤ n+2 := by
    rw [Family.order_cons,zero_ranks ps w e]
    dsimp
    omega
  have m := (L.atLaw P).residual_nn (ps.length+1)
  obtain ⟨u,v⟩ := L.residual_logs P (ps.length+1)
  refine Contrast.mean (fun Q => average_int f _ L.hd p b L.rp L.lt a m (l Q) u v) ?_
  filter_upwards [m] with z g
  unfold averageRead
  refine Contrast.mean (fun Q => at_length_int f _ L.hd p b L.rp L.lt a g.1 g.2 (l Q)) ?_
  exact .of_forall fun s => Contrast.position (logFamily f L.r s L.hd p b) a g.1 g.2 i w
    (by rw [zero_ranks ps w e]; omega)

theorem J_contrast (f : UnitTest n) (b : 0 < B) (p : 0 < q) (a : Inward.interior L.d B q x)
    (P : LogProb) (ps : List LogPair) (t : k+2*ps.length+2 ≤ n+2) :
    Contrast (fun Q => L.J f.k.val k x P (Q::ps)) := by
  simp only [J,List.length_cons]
  exact ((L.log_contrast f b p a P ps t true).add (L.log_contrast f b p a P ps t false)).scale _

lemma radial_int (b : 0 < B) (a : Inward.interior L.d B q x)
    {μ : Measure Sums} [IsFiniteMeasure μ] (m : ∀ᵐ z ∂μ, 0 ≤ z.1 ∧ 0 ≤ z.2)
    (w : List Slot) (k : ℕ) : Integrable (applySlots L.d (radialRead k L.d x) w) μ := by
  have j : Measurable (applySlots L.d (radialRead k L.d x) w ∘ positivePart) :=
    Readable.slots (F := fun _ => radialRead k L.d x) L.hd (radial_meas L.hd b a k) w
      (measurable_const (a := 0)) pos_meas (fun _ => le_max_left _ _) (fun _ => le_max_left _ _)
  refine .of_bound (j.aestronglyMeasurable.congr ?_) _
    (m.mono fun _ v => assigned_radial w L.hd v.1 v.2 b a k)
  filter_upwards [m] with z v
  rw [Function.comp_apply,pos_eq v.1 v.2]

lemma radial_contrast (b : 0 < B) (a : Inward.interior L.d B q x)
    (P : LogProb) (ps : List LogPair) (k : ℕ) (i : Bool) :
    Contrast (fun Q => choices (ps.map (fun u => (u,0))) (fun w =>
      ∫ z, applySlots L.d (radialRead k L.d x) ((i,Q,0)::w) z ∂(L.atLaw P).residual (ps.length+1))) := by
  apply Contrast.sum
  intro w _
  have m := (L.atLaw P).residual_nn (ps.length+1)
  refine Contrast.mean (fun Q => L.radial_int b a m _ k) ?_
  filter_upwards [m] with z g
  exact Contrast.position (radialFamily (k+ranks (positions w)) L.hd b) a g.1 g.2 i w le_rfl

theorem radialJ_contrast (b : 0 < B) (a : Inward.interior L.d B q x)
    (P : LogProb) (ps : List LogPair) (k : ℕ) :
    Contrast (fun Q => L.radialJ k x P (Q::ps)) := by
  simp only [radialJ,List.length_cons,Nat.succ_ne_zero,↓reduceIte]
  exact ((L.radial_contrast b a P ps k true).add (L.radial_contrast b a P ps k false)).scale _

end SparseLaw.Slope.LogInsert.Lists
