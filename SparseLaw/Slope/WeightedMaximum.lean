module

public import SparseLaw.Slope.Alternating
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section


/-! # The maximum principle after division by the positive harmonic function

A transition records the next mark and its sign. Its mass is
the unsigned insertion weight times the new H divided by the old H.
The drift weight is W/H, scaled to be at least one. A support point of
the opposite branch is enough, even when it has probability zero.
-/
open MeasureTheory Filter Topology Set
noncomputable section
namespace SparseLaw.Slope

structure ResponseChain where
  P : ℝ → Measure (ℝ × ℝ)
  W : ℝ → ℝ
  I : Set ℝ
  C : ℝ
  a : ℝ
  d : ℝ
  θ : ℝ
  Cpos : 0 < C
  apos : 0 < a
  dpos : 0 < d
  compact : IsCompact I
  ne : I.Nonempty
  dom : I ⊆ Ioi 0
  prob : ∀ t > 0, IsProbabilityMeasure (P t)
  states : ∀ t > 0, ∀ᵐ z ∂P t, 0 < z.1 ∧ |z.2| = 1
  branch : ∀ t > 0, (opposite C a d t, -1) ∈ (P t).support
  weight : ∀ t > 0, 1 ≤ W t
  gap : θ ∈ Ico (0:ℝ) 1
  drift : ∀ t > 0, t ∉ I → Integrable (fun z => W z.1) (P t) ∧
    (∫ z, W z.1 ∂P t) ≤ θ*W t

namespace ResponseChain
variable (K : ResponseChain) {R : ℝ → ℝ}

private lemma pos {t : ℝ} (ht : 0 < t) : 0 < K.W t := zero_lt_one.trans_le (K.weight t ht)

/-- A subharmonic function of controlled growth has its supremum on I. -/
theorem maximum (h : ContinuousOn R (Ioi 0)) (grow : ∃ B, ∀ t > 0, R t ≤ B*K.W t)
    (sub : ∀ t > 0, Integrable (fun z => R z.1) (K.P t) ∧ R t ≤ ∫ z, R z.1 ∂K.P t) :
    ∃ u > 0, ∀ t > 0, R t ≤ R u := by
  obtain ⟨u,hu,top⟩ := K.compact.exists_isMaxOn K.ne (h.mono K.dom)
  obtain ⟨B,hB⟩ := grow
  let e (t : ℝ) := (R t - R u)/K.W t
  let A := e '' Ioi 0
  have bound : BddAbove A := by
    refine ⟨B+|R u|, ?_⟩
    rintro _ ⟨t,(ht : 0 < t),rfl⟩
    unfold e
    rw [div_le_iff₀ (K.pos ht)]
    linarith only [hB t ht, neg_le_abs (R u),
      mul_le_mul_of_nonneg_left (K.weight _ ht) (abs_nonneg (R u))]
  have le (t : ℝ) (ht : 0 < t) : e t ≤ sSup A := le_csSup bound ⟨t,ht,rfl⟩
  refine ⟨u,K.dom hu,?_⟩
  intro t ht
  by_contra! fail
  have s : 0 < sSup A := (div_pos (sub_pos.mpr fail) (K.pos ht)).trans_le (le t ht)
  suffices sSup A ≤ sSup A*K.θ from (mul_lt_of_lt_one_right s K.gap.2).not_ge this
  refine csSup_le ⟨e t, t,ht,rfl⟩ ?_
  rintro _ ⟨v,(hv : 0 < v),rfl⟩
  change e v ≤ _
  unfold e
  rw [div_le_iff₀ (K.pos hv)]
  by_cases hi : v ∈ K.I
  · exact (sub_nonpos.mpr (top hi)).trans (mul_nonneg (mul_nonneg s.le K.gap.1) (K.pos hv).le)
  obtain ⟨i,d⟩ := K.drift v hv hi
  obtain ⟨j,b⟩ := sub v hv
  have := K.prob v hv
  have m := integral_mono_ae (j.sub (integrable_const (R u))) (i.const_mul (sSup A))
    ((K.states v hv).mono fun z hz => (div_le_iff₀ (K.pos hz.1)).mp (le z.1 hz.1))
  simp only [Pi.sub_apply, integral_sub j (integrable_const _), integral_const, probReal_univ,
    one_smul, integral_const_mul] at m
  linarith only [m,b,mul_le_mul_of_nonneg_left d s.le]

private lemma support_eq {μ : Measure (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {M : ℝ}
    (hz : z ∈ μ.support) (hc : ContinuousAt f z) (h : ∀ᵐ y ∂μ, f y = M) : f z = M := by
  by_contra n
  have a := Measure.mem_support_iff_forall _ |>.mp hz {y | f y ≠ M}
    (hc.preimage_mem_nhds (isOpen_ne.mem_nhds n))
  exact a.ne' (ae_iff.mp h)

private lemma op_pos {t : ℝ} (ht : 0 < t) : 0 < opposite K.C K.a K.d t :=
  div_pos K.Cpos (add_pos K.apos (div_pos ht K.dpos))

/-- Equality in the comparison propagates to every support point. -/
private lemma extremum {t : ℝ} (ht : 0 < t) {f : ℝ × ℝ → ℝ}
    (hc : ContinuousAt f (opposite K.C K.a K.d t,-1)) (hi : Integrable f (K.P t))
    {M : ℝ} (h : ∀ᵐ z ∂K.P t, f z ≤ M) (e : (∫ z, f z ∂K.P t) = M) :
    f (opposite K.C K.a K.d t,-1) = M := by
  have := K.prob t ht
  refine support_eq (K.branch _ ht) hc ?_
  exact (integral_eq_iff_of_ae_le hi (integrable_const M) h).mp (by simpa using e)

/-- At the base point the unsigned homogeneous equation has precisely
the multiples of H as solutions, expressed here as constant ratios. -/
theorem unsigned (h : ContinuousOn R (Ioi 0)) (grow : ∃ B, ∀ t > 0, |R t| ≤ B*K.W t)
    (eq : ∀ t > 0, Integrable (fun z => R z.1) (K.P t) ∧ R t = ∫ z, R z.1 ∂K.P t) :
    ∃ M, ∀ t > 0, R t = M := by
  obtain ⟨B,b⟩ := grow
  obtain ⟨u,hu,U⟩ := K.maximum h ⟨B,fun t ht => (le_abs_self _).trans (b t ht)⟩
    (fun t ht => ⟨(eq t ht).1, (eq t ht).2.le⟩)
  obtain ⟨v,hv,V⟩ := K.maximum (R := fun t => -R t) h.neg
    ⟨B,fun t ht => (neg_le_abs _).trans (b t ht)⟩
    (fun t ht => ⟨(eq t ht).1.neg,by rw [integral_neg, (eq t ht).2]⟩)
  have e : R u = R v := by
    apply propagated_equal K.Cpos K.apos K.dpos h hu hv
    intro t ht et
    have c : ContinuousAt (fun z : ℝ × ℝ => R z.1) (opposite K.C K.a K.d t,-1) :=
      (h.continuousAt (Ioi_mem_nhds (K.op_pos ht))).comp (f := Prod.fst) (x := (opposite K.C K.a K.d t, (-1:ℝ))) continuousAt_fst
    rcases et with e|e
    · exact K.extremum ht c (eq t ht).1
        ((K.states t ht).mono fun z hz => (U z.1 hz.1).trans_eq e.symm) (eq t ht).2.symm
    · exact neg_injective (K.extremum ht c.neg (eq t ht).1.neg
        ((K.states t ht).mono fun z hz => (V z.1 hz.1).trans_eq (congrArg Neg.neg e.symm))
        (by simp only [Pi.neg_apply, integral_neg,(eq t ht).2]))
  exact ⟨R u,fun t ht => le_antisymm (U t ht) (e.trans_le (neg_le_neg_iff.mp (V t ht)))⟩

/-- The signed homogeneous equation has trivial kernel throughout [0,1].
The signed and unsigned statements use exactly the same drift and support. -/
theorem signed {γ : ℝ} (hg : γ ∈ Icc (0:ℝ) 1)
    (h : ContinuousOn R (Ioi 0)) (grow : ∃ B, ∀ t > 0, |R t| ≤ B*K.W t)
    (eq : ∀ t > 0, Integrable (fun z => R z.1) (K.P t) ∧
      R t = γ * ∫ z, z.2*R z.1 ∂K.P t) : ∀ t > 0, R t = 0 := by
  let F (z : ℝ × ℝ) := z.2*R z.1
  have comp (t : ℝ) (ht : 0 < t) :
      |R t| ≤ γ * ∫ z, |R z.1| ∂K.P t := by
    rw [(eq t ht).2, abs_mul, abs_of_nonneg hg.1]
    apply mul_le_mul_of_nonneg_left _ hg.1
    refine (abs_integral_le_integral_abs).trans_eq (integral_congr_ae ?_)
    filter_upwards [K.states t ht] with z hz using by rw [abs_mul,hz.2,one_mul]
  obtain ⟨u,hu,U⟩ := K.maximum (R := fun t => |R t|) h.abs grow
    (fun t ht => ⟨(eq t ht).1.abs, (comp t ht).trans
      (mul_le_of_le_one_left (integral_nonneg fun _ => abs_nonneg _) hg.2)⟩)
  by_cases zero : R u = 0
  · exact fun t ht => abs_nonpos_iff.mp ((U t ht).trans_eq (by simp [zero]))
  have one : γ = 1 := by
    have := K.prob u hu
    have m := integral_mono_ae (eq u hu).1.abs (integrable_const |R u|)
      ((K.states u hu).mono fun z hz => U z.1 hz.1)
    rw [integral_const,probReal_univ,one_smul] at m
    exact le_antisymm hg.2 (le_of_mul_le_mul_right ((one_mul |R u|).trans_le
      ((comp u hu).trans (mul_le_mul_of_nonneg_left m hg.1))) (abs_pos.mpr zero))
  have z : R u = 0 := by
    apply alternating_zero K.Cpos K.apos K.dpos h hu rfl
    intro t ht e
    have a : R t = ∫ z, F z ∂K.P t := by simpa only [one, one_mul] using (eq t ht).2
    have nz : R t ≠ 0 := abs_pos.mp (e.symm ▸ abs_pos.mpr zero)
    have i : Integrable F (K.P t) := by
      by_contra n
      exact nz (a.trans (integral_undef n))
    have c : ContinuousAt F (opposite K.C K.a K.d t,-1) :=
      continuousAt_snd.mul ((h.continuousAt (Ioi_mem_nhds (K.op_pos ht))).comp (f := Prod.fst) (x := (opposite K.C K.a K.d t, (-1:ℝ))) continuousAt_fst)
    have b : ∀ᵐ z ∂K.P t, |F z| ≤ |R t| := by
      filter_upwards [K.states t ht] with z hz
      unfold F
      rw [abs_mul,hz.2,one_mul,e]
      exact U z.1 hz.1
    have E : F (opposite K.C K.a K.d t,-1) = R t := by
      rcases le_total 0 (R t) with l|l
      · exact K.extremum ht c i (b.mono fun z hz =>
          (le_abs_self _).trans (hz.trans_eq (abs_of_nonneg l))) a.symm
      · exact neg_injective (K.extremum ht c.neg i.neg (b.mono fun z hz =>
          (neg_le_abs _).trans (hz.trans_eq (abs_of_nonpos l))) (by simp only [Pi.neg_apply, integral_neg,a]))
    simpa [F,neg_eq_iff_eq_neg] using E
  exact (zero z).elim

end ResponseChain
end SparseLaw.Slope
