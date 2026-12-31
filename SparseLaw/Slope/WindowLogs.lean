module

public import SparseLaw.Slope.CompactPowers

@[expose] public section


/-! # Continuity of the conditional log law through degree one

For a sequence above one, use the zero-width law at the moving
degree or the one-message diagonal at degree one. On the critical face
itself use continuity of the cubic fixed laws. The arguments meet
because the diagonal identifies the same cubic law.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival
open Stationary Stationary.Tree PoissonLaw Slightly LogInsert

abbrev PositiveWindow := ↥interiorWindow

namespace PositiveWindow
variable (w : PositiveWindow)

def d := w.val.1.toNNReal
lemma degree : (w.d:ℝ) = w.val.1 := Real.coe_toNNReal _ (zero_le_one.trans w.property.1)
lemma pos (h : 1 < w.val.1) : 1 < (w.d:ℝ) := by rwa [degree]

def price (h : 1 < w.val.1) : Price :=
  ⟨1-(w.val.1-1)*w.val.2,sub_pos.mpr w.property.2.2,
    sub_lt_self _ (mul_pos (sub_pos.mpr h) w.property.2.1)⟩

lemma coordinate (h : 1 < w.val.1) : (1-(w.price h:ℝ))/((w.d:ℝ)-1) = w.val.2 := by
  rw [degree]
  change (1-(1-_*_))/_ = _
  rw [sub_sub_cancel,mul_div_cancel_left₀ _ (sub_pos.mpr h).ne']

def marks := if h : 1 < w.val.1 then liveLaw (w.pos h) (w.price h) else cubicLaw w.property.2.1

lemma above (h : 1 < w.val.1) : w.marks = liveLaw (w.pos h) (w.price h) := dite_eq_left h
lemma face (h : w.val.1 = 1) : w.marks = cubicLaw w.property.2.1 := dite_eq_right (not_lt.mpr h.le)

variable {w} {u : ℕ → PositiveWindow}

lemma from_above (L : Tendsto u atTop (𝓝 w)) (h : ∀ n, 1 < (u n).val.1) :
    Tendsto (fun n => logLaw (u n).marks) atTop (𝓝 (logLaw w.marks)) := by
  have U := ((continuous_subtype_val.tendsto w).comp L)
  have D : Tendsto (fun n => ((u n).d:ℝ)) atTop (𝓝 w.val.1) := by
    simpa only [degree] using! U.fst_nhds
  have z n := (u n).pos (h n)
  let q n := (u n).price (h n)
  simp_rw [fun n => (u n).above (h n)]
  rcases w.property.1.eq_or_lt with j|j
  · rw [w.face j.symm]
    rw [← j] at D
    let P : Critical w.val.2 :=
      ⟨fun n => (u n).d,q,z,D,w.property.2.1,U.snd_nhds.congr fun n => ((u n).coordinate (h n)).symm⟩
    exact P.live_logs
  rw [w.above j]
  have T : Tendsto (fun n => ((u n).d:ℝ)) atTop (𝓝 (w.d:ℝ)) := by rwa [degree]
  have Q : Tendsto (fun n => (q n:ℝ)) atTop (𝓝 (w.price j:ℝ)) :=
    ((U.fst_nhds.sub_const 1).mul U.snd_nhds).const_sub 1
  exact moving_logs (w.pos j) z T (w.price j) Q

lemma on_face (L : Tendsto u atTop (𝓝 w)) (h : ∀ n, (u n).val.1 = 1) :
    Tendsto (fun n => logLaw (u n).marks) atTop (𝓝 (logLaw w.marks)) := by
  have U := (continuous_subtype_val.tendsto w).comp L
  have e : w.val.1 = 1 := tendsto_nhds_unique U.fst_nhds
    (tendsto_const_nhds.congr fun n => (h n).symm)
  rw [w.face e]
  simp_rw [fun n => (u n).face (h n)]
  have V := fixed_continuous (fun n => fix_fixed (u n).property.2.1) U.snd_nhds w.property.2.1
  have i : ∀ n, IsProbabilityMeasure (fix ((u n).val.2-1)) := fun n => (fix_fixed (u n).property.2.1).prob
  exact log_limit (cubic_pos w.property.2.1)
    (y := fun n => cubicLaw (u n).property.2.1) (real_limit (μ := fun n => fix ((u n).val.2-1)) w.property.2.1 V)

theorem continuous_logs : Continuous (fun w : PositiveWindow => logLaw w.marks) := by
  refine continuous_iff_continuousAt.mpr fun w => tendsto_iff_seq_tendsto.mpr fun u L => ?_
  refine tendsto_of_subseq_tendsto fun φ e => ?_
  by_cases h : ∀ᶠ n in atTop, 1 < (u (φ n)).val.1
  · obtain ⟨N,H⟩ := eventually_atTop.mp h
    exact ⟨fun n => n+N,from_above ((L.comp e).comp (tendsto_add_atTop_nat N))
      (fun n => H (n+N) (by omega))⟩
  obtain ⟨ψ,m,H⟩ := extraction_of_frequently_atTop
    (show ∃ᶠ n in atTop, ¬ 1 < (u (φ n)).val.1 from not_eventually.mp h)
  exact ⟨ψ,on_face ((L.comp e).comp m.tendsto_atTop) fun n =>
    le_antisymm (le_of_not_gt (H n)) (u (φ (ψ n))).property.1⟩

theorem powers {K : Set PositiveWindow} (C : IsCompact K) :
    ∃ r ∈ Ioc (0:ℝ) 1, ∃ B > (0:ℝ), ∀ w ∈ K, twoPowers w.marks r B := by
  obtain ⟨r,p,B,b,H,J⟩ := compact_powers (C.image continuous_subtype_val)
    (fun _ h => by obtain ⟨w,_,rfl⟩ := h; exact w.property)
  refine ⟨r,p,B,b,fun w h => ?_⟩
  have v := mem_image_of_mem (f := Subtype.val) h
  rcases w.property.1.eq_or_lt with e|e
  · rw [w.face e.symm]
    have j : (1,w.val.2) ∈ Subtype.val '' K := by rw [e]; exact v
    exact J _ j
  rw [w.above e]
  apply H
  rw [w.coordinate e,w.degree]
  exact v

end PositiveWindow
end SparseLaw.Slope.Survival
