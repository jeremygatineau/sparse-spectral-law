module

public import SparseLaw.Slope.ConditionalJetActual

@[expose] public section


/-! # Recovering the original amplitude squared -/
open MeasureTheory Filter Set Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet
open Stationary.Tree Parameters Slope.Survival.Corner Slope.Survival.Corner.Trial

variable {I : Type} {P : I → Parameters} {l : Filter (Node I)}
  {k : ℕ} {u v : Node I → Ω → ℝ}

lemma Regular.congr (h : Regular k P l u) (m : ∀ i, Measurable (v i))
    (e : ∀ᶠ i in l, u i =ᵐ[(base P i).env] v i) : Regular k P l v := by
  have H : Tame (base P) l v := by
    refine ⟨m,fun p hp => ?_⟩
    obtain ⟨C,c,y⟩ := h.tame.control p hp
    refine ⟨C,c,?_⟩
    filter_upwards [e,y] with i a b
    exact ⟨b.1.ae_eq a,(congrArg ENNReal.toReal (eLpNorm_congr_ae a.symm)).trans_le b.2⟩
  induction k generalizing I with
  | zero => exact H
  | succ k ih =>
    refine ⟨H,ih h.2.1 (fun _ => m _) (left.eventually e) (H.comp left),
      ih h.2.2.1 (fun _ => m _) (right.eventually e) (H.comp (φ := active) right),?_⟩
    have d : ∀ᶠ i in pairs l, diff u i =ᵐ[(base (base P) i).env] diff v i := by
      filter_upwards [left.eventually e,right.eventually e] with i a b
      filter_upwards [a,b] with w x y
      simp only [diff,x,y]
    have n (i) : Measurable (diff v i) := ((m _).sub (m _)).const_mul _
    refine ih h.2.2.2 n d ⟨n,fun p hp => ?_⟩
    obtain ⟨C,c,y⟩ := h.2.2.2.tame.control p hp
    refine ⟨C,c,?_⟩
    filter_upwards [d,y] with i a b
    exact ⟨b.1.ae_eq a,(congrArg ENNReal.toReal (eLpNorm_congr_ae a.symm)).trans_le b.2⟩

lemma axis {l : Filter (Node I)} (h : Tendsto Prod.snd l (𝓝 (0:ℝ))) :
    Regular k P l (fun i _ => i.2) := by
  have t : Tame (base P) l (fun i _ => i.2) := by
    refine Tame.of_bound zero_le_one (fun _ => measurable_const) ?_
    have a := h.abs
    rw [abs_zero] at a
    filter_upwards [a.eventually (gt_mem_nhds one_pos)] with i e _
    exact e.le
  induction k generalizing I with
  | zero => exact t
  | succ k ih =>
    refine ⟨t,Regular.fixed (a := fun i : Node I => fun _ => i.2) (t.comp left),
      ih (h.comp right) (t.comp (φ := active) right),?_⟩
    apply (Regular.const 1).congr (fun _ => measurable_const)
    filter_upwards [distinct] with i a
    exact .of_forall fun _ => (inv_mul_cancel₀ (sub_ne_zero.mpr a)).symm

namespace Family
variable {D : ℝ≥0} (R : Family D)
lemma coordinate : Tendsto Prod.snd (near D) (𝓝 (0:ℝ)) := tendsto_snd.mono_right nhdsWithin_le_nhds

lemma delta (h : 1 < (D:ℝ)) (k : ℕ) :
    Regular k degree (near D) (fun i _ => R.δ i) := by
  have m : Regular k degree (near D) (fun i _ => (base degree i).s) := by
    refine Regular.fixed (a := fun j : Degree D => fun _ => (degree j).s)
      (Tame.of_bound zero_le_one (fun _ => measurable_const) (.of_forall fun i _ => ?_))
    rw [abs_of_pos (degree i.1).hs]
    exact (degree i.1).survival_lt.le
  have d : Regular k degree (near D) (fun i _ => (base degree i).d) := by
    refine Regular.fixed (a := fun j : Degree D => fun _ => (degree j).d)
      (Tame.of_bound D.coe_nonneg (fun _ => measurable_const) (.of_forall fun i _ => ?_))
    rw [abs_of_pos (degree i.1).dp]
    exact i.1.property.2
  have x := (Regular.const 1).sub (m.mul (axis coordinate))
  refine ((R.regular h k).2.mul ((d.mul d).mul x)).congr (fun _ => measurable_const) ?_
  filter_upwards [R.actual] with i e
  apply Filter.Eventually.of_forall
  intro y
  rcases e with ⟨a,b,c,_⟩|⟨T,a,b,c,_⟩
  · simp [b,c]
  change R.t i * (((i.1.val:ℝ)*i.1.val)*(1-s i.1.val*i.2)) = R.δ i
  rw [b,c,a,← T.price,← sq,tilt,div_mul_cancel₀ _ (zero_lt_one.trans_le T.denom).ne']

end Family
end SparseLaw.Slightly.ConditionalJet
