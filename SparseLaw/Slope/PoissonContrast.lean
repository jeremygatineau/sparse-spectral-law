module

public import SparseLaw.Slope.PoissonReadPrice

@[expose] public section


/-! # Affinity in a distinguished signed position -/
open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Weak

structure Contrast (F : LogPair → ℝ) : Prop where
  sub : ∀ U V T : LogProb, F (U.pair V) = F (T.pair V) - F (T.pair U)
  blend : ∀ U V T : LogProb, ∀ t ∈ Icc (0:ℝ) 1, F (T.pair (U.blend V t)) =
    (1-t)*F (T.pair U)+t*F (T.pair V)

namespace Contrast
variable {F G : LogPair → ℝ}

lemma add (h : Contrast F) (g : Contrast G) : Contrast (fun p => F p+G p) := by
  constructor
  · intro U V T
    rw [h.sub U V T,g.sub U V T]; ring
  intro U V T t p
  rw [h.blend U V T t p,g.blend U V T t p]; ring

lemma scale (h : Contrast F) (c : ℝ) : Contrast (fun p => c*F p) := by
  constructor
  · intro U V T
    rw [h.sub U V T]; ring
  intro U V T t p
  rw [h.blend U V T t p]; ring

lemma mean {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {H : LogPair → Ω → ℝ}
    (i : ∀ P, Integrable (H P) μ) (h : ∀ᵐ z ∂μ, Contrast (fun P => H P z)) :
    Contrast (fun P => ∫ z, H P z ∂μ) := by
  constructor
  · intro U V T
    rw [← integral_sub (i _) (i _)]
    exact integral_congr_ae (h.mono fun z a => a.sub U V T)
  intro U V T t p
  rw [← integral_const_mul,← integral_const_mul,← integral_add ((i _).const_mul _) ((i _).const_mul _)]
  exact integral_congr_ae (h.mono fun z a => a.blend U V T t p)

lemma sum {H : LogPair → List Slot → ℝ} (ps : List Ranked)
    (h : ∀ w, w.map Prod.snd = ps → Contrast (fun P => H P w)) :
    Contrast (fun P => choices ps (H P)) := by
  induction ps generalizing H with
  | nil => exact h [] rfl
  | cons p ps ih =>
    exact (ih (H := fun P w => H P ((true,p)::w)) (fun w e => h _ (by simp [e]))).add
      (ih (H := fun P w => H P ((false,p)::w)) (fun w e => h _ (by simp [e])))

lemma linear {f : ℝ → ℝ} (i : ∀ P : LogProb, Integrable f P.law) :
    Contrast (fun P => P.applyDiff f) := by
  constructor
  · intro U V T
    simp only [LogPair.applyDiff,LogProb.pair]
    ring
  intro U V T t p
  simp only [LogPair.applyDiff,LogProb.pair]
  rw [U.blend_law V p,integral_add_measure ((i U).smul_measure ENNReal.ofReal_ne_top)
    ((i V).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    smul_eq_mul,smul_eq_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr p.2),ENNReal.toReal_ofReal p.1]
  ring

theorem position {d B q y : ℝ} {N k : ℕ} {z : Sums} (T : Family d B q N)
    (a : Inward.interior d B q y) (u : 0 ≤ z.1) (v : 0 ≤ z.2)
    (i : Bool) (ps : List Slot) (t : k+ranks (positions ps) ≤ N) :
    Contrast (fun P => applySlots d (T.F k y) ((i,P,0)::ps) z) :=
  linear (f := fun x => applySlots d (T.F k y) ps (addMark d i z x))
    (fun P => T.mark_integrable a u v ps i t P.moment)

end Contrast
end SparseLaw.Slope.LogInsert.Inward
