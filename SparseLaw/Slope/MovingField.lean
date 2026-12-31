module

public import SparseLaw.Slope.WidthPower
public import SparseLaw.Slope.JointUnique

@[expose] public section


/-! # Positive width with degree and price both varying -/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Stationary Stationary.Tree
namespace Moving
abbrev Params := ℝ × ℝ × ℝ
abbrev domain := Ioi (1:ℝ) ×ˢ quadrant
def degree (z : Params) := z.1.toNNReal

lemma dp {z : Params} (h : z ∈ domain) : 0 < (degree z:ℝ) := by
  have j : 1 < z.1 := h.1
  rw [degree,Real.coe_toNNReal _ (zero_lt_one.trans j).le]
  exact zero_lt_one.trans j

def field (z : Params) : ProbabilityMeasure ℝ :=
  if h : z ∈ domain then fieldLaw (dp h) z.2 else diracProba 0
lemma fixed {z : Params} (h : z ∈ domain) : Fixed (degree z) z.2.1 z.2.2 (field z : Measure ℝ) := by
  rw [field,dite_eq_left h]
  exact field_fixed _ h.2

lemma degree_limit {z : ℕ → Params} {x : Params} (Z : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun n => (degree (z n):ℝ)) atTop (𝓝 (degree x:ℝ)) :=
  (show Continuous fun y => (degree y:ℝ) by unfold degree; fun_prop).continuousAt.tendsto.comp Z

lemma bounds {z : Params} (h : z ∈ domain) :
    ∀ᵐ y ∂(field z : Measure ℝ), y ∈ Icc 0 (1/z.2.2) := by
  rw [field,dite_eq_left h]
  exact field_range _ h.2

theorem continuous : ContinuousOn field domain := by
  intro x hx W hW
  change ∀ᶠ z in 𝓝[domain] x, field z ∈ W
  by_contra! bad
  let S := {z | field z ∉ W ∧ z ∈ domain}
  obtain ⟨z,H,L⟩ := mem_closure_iff_seq_limit.mp (show x ∈ closure S from
    mem_closure_iff_frequently.mpr (frequently_nhdsWithin_iff.mp bad))
  let u := fun n => field (z n)
  have t : IsTightMeasureSet (range fun n => (u n : Measure ℝ)) := by
    apply Eigen.tight_range
    intro ε he
    have p : 0 < x.2.2 := hx.2.2
    refine ⟨Icc 0 (1/(x.2.2/2)),isCompact_Icc,?_⟩
    filter_upwards [L.snd_nhds.snd_nhds.eventually (lt_mem_nhds (half_lt_self p))] with n j
    have a : ∀ᵐ y ∂(u n : Measure ℝ), y ∈ Icc 0 (1/(x.2.2/2)) :=
      (bounds (H n).2).mono fun _ k =>
        ⟨k.1,k.2.trans (one_div_le_one_div_of_le (half_pos p) j.le)⟩
    have e : (u n : Measure ℝ) (Icc 0 (1/(x.2.2/2)))ᶜ = 0 := ae_iff.mp a
    simpa only [measureReal_def,e,ENNReal.toReal_zero] using he.le
  obtain ⟨μ, -, φ,hφ,Q⟩ := (isCompact_closure_of_isTightMeasureSet (S := range u)
    (t.subset (by rintro _ ⟨_,⟨j,rfl⟩,rfl⟩; exact ⟨j,rfl⟩))).tendsto_subseq
      fun j => subset_closure (mem_range_self j)
  have F : Fixed (degree x) x.2.1 x.2.2 (μ : Measure ℝ) :=
    closed_fixed (m := fun n => asLaw (u (φ n))) (a := asLaw μ) (dp hx) hx.2.1
      (degree_limit (L.comp hφ.tendsto_atTop)) (L.snd_nhds.fst_nhds.comp hφ.tendsto_atTop)
      (L.snd_nhds.snd_nhds.comp hφ.tendsto_atTop)
      (fun n => (show 0 < (z (φ n)).2.2 from (H _).2.2.2).le)
      (fun n => fixed (H _).2) Q
  have e : μ = field x := Subtype.ext (F.unique (dp hx) hx.2.1 hx.2.2 (fixed hx))
  rw [e] at Q
  obtain ⟨n,h⟩ := (Q.eventually hW).exists
  exact (H _).1 h

abbrev LawSpace := ProbabilityMeasure ℝ
abbrev Data := Params × LawSpace
def atBase (b : LogInsert.Base) : Params := (b.d,b.q,0)
def input (z : Data) := pm (mixture (degree z.1) z.1.2.2 (asLaw z.2))
lemma degree_at (b : LogInsert.Base) : degree (atBase b) = b.d := by simp [degree,atBase]

theorem weak_input (b : LogInsert.Base) :
    Tendsto input (𝓝 (atBase b,pm b.a)) (𝓝 (pm (mixture b.d 0 b.a))) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro w W
  have D := degree_limit W.fst_nhds
  rw [degree_at] at D
  exact input_limit (m := fun n => asLaw (w n).2) (a := b.a) (v := fun n => (w n).1.2.2)
    b.dp D W.fst_nhds.snd_nhds.snd_nhds W.snd_nhds

end Moving
end SparseLaw.Slope.Survival
