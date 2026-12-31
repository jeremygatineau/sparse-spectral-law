module

public import SparseLaw.Slope.PoissonPriceJet

@[expose] public section


/-! # Joint measurability of all the fixed-list derivatives -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Chart Weak Length
variable {d B q y : ℝ} {n k : ℕ}

lemma parameter_limit {Ω : Type} [MeasurableSpace Ω] {F : ℝ → Ω → ℝ} {G : Ω → ℝ}
    (h : ∀ᶠ x in 𝓝 y, Measurable (F x))
    (a : ∀ z, HasDerivAt (fun x => F x z) (G z) y) : Measurable G := by
  classical
  let U := {x | Measurable (F x)}
  let l := 𝓝[≠] y
  have j : ∀ᶠ x in l, x ∈ U := h.filter_mono nhdsWithin_le_nhds
  let t := fun x => if x ∈ U then x else y
  have e : Tendsto t l l := tendsto_id.congr' (j.mono fun x p => by simp [t,p])
  have m (x : ℝ) : Measurable (F (t x)) := by
    unfold t
    split
    · assumption
    exact h.self_of_nhds
  refine measurable_of_tendsto_metrizable' l
    (f := fun x z => (F (t x) z-F y z)/(t x-y))
    (fun x => ((m x).sub h.self_of_nhds).div_const _) (tendsto_pi_nhds.mpr fun z => ?_)
  exact ((a z).tendsto_slope.comp e).congr fun _ => slope_def_field _ _ _

def Readable (F : ℝ → Sums → ℝ) :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {s : Ω → ℝ} {z : Ω → Sums},
    Measurable s → Measurable z → (∀ w, 0 ≤ (z w).1) → (∀ w, 0 ≤ (z w).2) →
      Measurable (fun w => F (s w) (z w))

variable (h : 1 < d) (b : 0 < B) (a : Inward.interior d B q y)
include h b a

lemma log_meas (p : 0 < q) (f : UnitTest n) (l : k ≤ n+2) (r : ℝ) :
    Readable (fun s => logRead f.k.val k d r s y) := by
  induction k generalizing y with
  | zero =>
    intro Ω _ s z m i _ _
    simp only [logRead,iteratedDeriv_zero]
    refine Measurable.ite (measurableSet_eq_fun i.fst measurable_const) measurable_const ?_
    apply (anti_cont _).measurable.comp
    exact (((mf _ _).log.comp m).add i.fst.log).sub ((i.fst.mul i.snd).const_add _).log
  | succ k ih =>
    intro Ω _ s z m i u v
    exact parameter_limit (F := fun x w => logRead f.k.val k d r (s w) x (z w))
      ((interior_near a).mono fun _ j => ih j (by omega) m i u v)
      (fun w => log_next h p b a f (by omega) r _ (u w) (v w))

lemma radial_meas (k : ℕ) : Readable (fun _ => radialRead k d y) := by
  induction k generalizing y with
  | zero =>
    intro Ω _ s z m i _ _
    simp only [radialRead,iteratedDeriv_zero]
    fun_prop
  | succ k ih =>
    intro Ω _ s z m i u v
    exact parameter_limit (F := fun x w => radialRead k d x (z w))
      ((interior_near a).mono fun _ j => ih j m i u v)
      (fun w => radial_next h b a k (u w) (v w))

omit b a in
lemma Readable.slots {F : ℝ → Sums → ℝ} (m : Readable F) (ps : List Slot) :
    Readable (fun s => applySlots d (F s) ps) := by
  induction ps with
  | nil => exact m
  | cons p ps ih =>
    intro Ω _ s z i j u v
    have dp := zero_lt_one.trans h
    have a : Measurable (fun w : Ω × ℝ => applySlots d (F (s w.1)) ps
        (addMark d p.1 (z w.1) w.2)) := by
      apply ih (i.comp measurable_fst)
      · unfold addMark; cases p.1 <;> simp <;> fun_prop
      · intro w; unfold addMark; have := u w.1; split <;> dsimp <;> positivity
      intro w; unfold addMark; have := v w.1; split <;> dsimp <;> positivity
    exact (a.stronglyMeasurable.integral_prod_right' (ν := p.2.1.ν)).measurable.sub
      (a.stronglyMeasurable.integral_prod_right' (ν := p.2.1.μ)).measurable

end SparseLaw.Slope.LogInsert.Inward
