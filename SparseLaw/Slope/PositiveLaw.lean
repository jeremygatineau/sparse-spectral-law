module

public import SparseLaw.Slope.WeakLive

@[expose] public section


/-! # Weak continuity of the physical laws at positive width

The positive width bounds every message by its reciprocal. Passing to
a limit in the fixed equation identifies every subsequential law by
positive-width uniqueness.
-/
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Stationary Stationary.Tree
abbrev quadrant := Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)

variable {d : ℝ≥0} (hd : 0 < (d:ℝ))

def fieldLaw (hd : 0 < (d:ℝ)) (x : ℝ × ℝ) : ProbabilityMeasure ℝ :=
  if h : x ∈ quadrant then pm ⟨physical d x.1 x.2,(stationary_spec hd h.1 h.2).2.1.prob⟩
  else diracProba 0

def asLaw (m : ProbabilityMeasure ℝ) : RealLaw := ⟨m,m.prop⟩

lemma field_eq {x : ℝ × ℝ} (h : x ∈ quadrant) :
    (fieldLaw hd x : Measure ℝ) = physical d x.1 x.2 := by rw [fieldLaw,dite_eq_left h]; rfl

lemma field_fixed {x : ℝ × ℝ} (h : x ∈ quadrant) :
    Fixed d x.1 x.2 (fieldLaw hd x : Measure ℝ) := by
  rw [field_eq hd h]
  exact (stationary_spec hd h.1 h.2).2.1

lemma field_range {x : ℝ × ℝ} (h : x ∈ quadrant) :
    ∀ᵐ y ∂(fieldLaw hd x : Measure ℝ), y ∈ Icc 0 (1/x.2) := by
  rw [field_eq hd h,physical]
  apply (ae_map_iff (stationary_spec hd h.1 h.2).1.aemeasurable measurableSet_Icc).mpr
  have j := inputs_law hd h.1 h.2
  filter_upwards [stationary_eq hd h.1 h.2,j.nonneg,j.bounded h.1 h.2] with w e i k
  exact ⟨i.trans_eq e.symm,e.trans_le k⟩

theorem field_cont : ContinuousOn (fieldLaw hd) quadrant := by
  intro x hx W hW
  change ∀ᶠ z in 𝓝[quadrant] x, fieldLaw hd z ∈ W
  by_contra! bad
  let S := {z | fieldLaw hd z ∉ W ∧ z ∈ quadrant}
  obtain ⟨z,H,L⟩ := mem_closure_iff_seq_limit.mp (show x ∈ closure S from
    mem_closure_iff_frequently.mpr (frequently_nhdsWithin_iff.mp bad))
  let u := fun n => fieldLaw hd (z n)
  have t : IsTightMeasureSet (range fun n => (u n : Measure ℝ)) := by
    apply Eigen.tight_range
    intro ε he
    have p : 0 < x.2 := hx.2
    refine ⟨Icc 0 (1/(x.2/2)),isCompact_Icc,?_⟩
    filter_upwards [L.snd_nhds.eventually (lt_mem_nhds (half_lt_self p))] with n j
    have a : ∀ᵐ y ∂(u n : Measure ℝ), y ∈ Icc 0 (1/(x.2/2)) :=
      (field_range hd (H n).2).mono fun _ k =>
        ⟨k.1,k.2.trans (one_div_le_one_div_of_le (half_pos p) j.le)⟩
    have e : (u n : Measure ℝ) (Icc 0 (1/(x.2/2)))ᶜ = 0 := ae_iff.mp a
    simpa only [measureReal_def,e,ENNReal.toReal_zero] using he.le
  obtain ⟨μ, -, φ,hφ,Q⟩ := (isCompact_closure_of_isTightMeasureSet (S := range u)
    (t.subset (by rintro _ ⟨_,⟨j,rfl⟩,rfl⟩; exact ⟨j,rfl⟩))).tendsto_subseq
      fun j => subset_closure (mem_range_self j)
  have F : Fixed d x.1 x.2 (μ : Measure ℝ) :=
    closed_fixed (m := fun n => asLaw (u (φ n))) (a := asLaw μ) hd hx.1
      (ds := fun _ => d) tendsto_const_nhds (L.fst_nhds.comp hφ.tendsto_atTop)
      (L.snd_nhds.comp hφ.tendsto_atTop) (fun n => (show 0 < (z (φ n)).2 from (H _).2.2).le)
      (fun n => field_fixed hd (H _).2) Q
  have e : μ = fieldLaw hd x := Subtype.ext (F.unique hd hx.1 hx.2 (field_fixed hd hx))
  rw [e] at Q
  obtain ⟨n,h⟩ := (Q.eventually hW).exists
  exact (H _).1 h

end SparseLaw.Slope.Survival
