module

public import SparseLaw.Slope.PoissonMixedBound
public import SparseLaw.Slope.MixedBox

@[expose] public section


/-! # Slicing a mixed derivative budget along log marks -/
open MeasureTheory Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Chart Weak

def marks (I : Type) [DecidableEq I] : Chart (I → ℝ) I where
  valid _ := True
  move i x t := fun j => x j + if j = i then t else 0
  base i x := by simp

variable {I : Type} [DecidableEq I] {f g : (I → ℝ) → ℝ} {M : ℝ} {n : ℕ}

lemma together (i : I) (x : I → ℝ) (t u : ℝ) :
    (marks I).move i ((marks I).move i x t) u = (marks I).move i x (t+u) := by
  funext j
  by_cases h : j = i <;> simp [marks,h,add_assoc]

lemma commute (i j : I) (x : I → ℝ) (t u : ℝ) :
    (marks I).move i ((marks I).move j x t) u =
      (marks I).move j ((marks I).move i x u) t := by
  funext k
  simp only [marks]
  ring

lemma slice_deriv {i : I} (h : (marks I).Partial i f g) (x : I → ℝ) (t : ℝ) :
    HasDerivAt (fun u => f ((marks I).move i x u)) (g ((marks I).move i x t)) t := by
  have e := h ((marks I).move i x t) trivial
  simp_rw [together] at e
  have d : HasDerivAt (fun u => u-t) 1 t := (hasDerivAt_id' t).sub_const t
  have a := (e.comp_of_eq t d (sub_self t).symm)
  simpa only [Function.comp_def,add_sub_cancel,mul_one] using a

lemma slice (h : (marks I).Bound n M f) (i : I) (x : I → ℝ) :
    SmoothBound n (fun t => f ((marks I).move i x t)) M := by
  induction n generalizing f with
  | zero =>
    apply SmoothBound.zero _ (fun _ => h.val _ trivial)
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have e := h.cont i ((marks I).move i x t) trivial
    simp_rw [together] at e
    have c : Tendsto (fun u => u-t) (𝓝 t) (𝓝 0) := by simpa using (tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 t) (𝓝 t)).sub_const t
    simpa only [Function.comp_def,add_sub_cancel,add_zero,ContinuousAt] using e.tendsto.comp c
  | succ n ih =>
    have b0 := h.val
    unfold Bound at h
    rw [Jet] at h
    obtain ⟨g,d,b⟩ := h.2 i
    exact SmoothBound.step (fun _ => b0 _ trivial) (slice_deriv d x) (ih b)

variable {d B q y : ℝ} {F : State I → ℝ}
lemma freeze (p : ∀ x : I → ℝ, (window I d B q).valid (y,x))
    (h : (window I d B q).Bound n M F) :
    (marks I).Bound n M (fun x => F (y,x)) := by
  induction n generalizing F with
  | zero => exact ⟨fun x _ => h.val _ (p x),fun i x _ => h.cont (some i) _ (p x)⟩
  | succ n ih =>
    unfold Bound at h ⊢
    rw [Jet] at h ⊢
    refine ⟨fun x _ => h.1 _ (p x),fun i => ?_⟩
    obtain ⟨g,t,b⟩ := h.2 (some i)
    exact ⟨_,fun x _ => t _ (p x),ih b⟩

end SparseLaw.Slope.LogInsert.Inward
