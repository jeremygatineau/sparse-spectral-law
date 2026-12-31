module

public import Mathlib.MeasureTheory.Function.Floor
public import SparseLaw.MessageLaw.Finite
public import SparseLaw.Tree.Realization
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Finite approximations from below of the stationary message -/

noncomputable section
namespace SparseLaw.MessageLaw
open MeasureTheory ProbabilityTheory Stationary.Tree PoissonMoments
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {B δ : ℝ}

/-- On a finite range even arbitrary tests give measurable compositions. -/
lemma measurable_test {r : ℝ → ℝ} (hr : Measurable r) (hf : (Set.range r).Finite)
    (f : ℝ → ℝ) : Measurable (fun x => f (r x)) := by
  let := hf.fintype
  exact (measurable_of_countable (fun x : Set.range r => f x)).comp
    (hr.subtype_mk (h := fun x => Set.mem_range_self x))

lemma finiteLaw_of_range [IsProbabilityMeasure μ] (mx : Measurable X)
    (hf : (Set.range X).Finite) (hn : ∀ w, 0 ≤ X w) :
    ∃ P : FiniteLaw, ∀ f : ℝ → ℝ, (∫ w, f (X w) ∂μ) = P.E f := by
  let := hf.fintype
  let Z : Ω → Set.range X := Set.rangeFactorization X
  have mz : Measurable Z := mx.subtype_mk
  let p := fun x : Set.range X => (μ.map Z).real {x}
  have e (f : ℝ → ℝ) : (∫ w, f (X w) ∂μ) = ∑ x : Set.range X, p x * f x := by
    have m := measurable_of_countable (fun x : Set.range X => f x)
    change (∫ w, f (Z w) ∂μ) = _
    rw [← integral_map mz.aemeasurable m.aestronglyMeasurable, integral_fintype .of_finite]
    rfl
  have t : ∑ x, p x = 1 := by simpa using (e (fun _ => 1)).symm
  refine ⟨FiniteLaw.of p Subtype.val (fun _ => measureReal_nonneg) t ?_, e⟩
  rintro ⟨_, w, rfl⟩
  exact hn w

/-- Cap before discretizing so the range is finite even off the full-measure set. -/
theorem exists_round [IsProbabilityMeasure μ] (mx : Measurable X)
    (hb : ∀ᵐ w ∂μ, 0 ≤ X w ∧ X w ≤ B) (hδ : 0 < δ) :
    ∃ (P : FiniteLaw) (r : ℝ → ℝ), Measurable r ∧ (Set.range r).Finite ∧
      (∀ x, 0 ≤ r x) ∧ (∀ᵐ w ∂μ, r (X w) ≤ X w ∧ X w ≤ r (X w) + δ) ∧
      ∀ f : ℝ → ℝ, (∫ w, f (r (X w)) ∂μ) = P.E f := by
  let r := fun x : ℝ => (⌊min x B / δ⌋₊ : ℝ) * δ
  have mr : Measurable r :=
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      ((measurable_id.min (measurable_const (a := B))).div_const δ).nat_floor).mul_const δ
  have fr : (Set.range r).Finite := by
    refine ((Set.finite_Iic ⌊B / δ⌋₊).image (fun n : ℕ => (n : ℝ) * δ)).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨_, Nat.floor_mono (div_le_div_of_nonneg_right (min_le_right x B) hδ.le), rfl⟩
  have nr (x) : 0 ≤ r x := mul_nonneg (Nat.cast_nonneg _) hδ.le
  obtain ⟨P, e⟩ := finiteLaw_of_range (μ := μ) (mr.comp mx)
    (fr.subset (Set.range_comp_subset_range _ _)) (fun w => nr (X w))
  refine ⟨P, r, mr, fr, nr, ?_, e⟩
  filter_upwards [hb] with w hw
  dsimp [r]
  rw [min_eq_left hw.2]
  refine ⟨(le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg hw.1 hδ.le)), ?_⟩
  simpa [add_mul] using ((div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (X w / δ))).le

/-- The same event controls every count, including a random count. -/
lemma input_round_le {C Y : ℕ → Ω → ℝ} {d : ℝ} (hd : 0 < d)
    (h : ∀ i, ∀ᵐ w ∂μ, Y i w ≤ C i w ∧ C i w ≤ Y i w + δ) :
    ∀ᵐ w ∂μ, ∀ (k : ℕ) (a : ℝ), |input C a d k w - input Y a d k w| ≤ k * δ / d := by
  filter_upwards [ae_all_iff.mpr h] with w hw
  intro k a
  unfold input
  rw [add_sub_add_left_eq_sub, ← sub_div, ← Finset.sum_sub_distrib,
    abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hw i).1) hd.le)]
  apply div_le_div_of_nonneg_right _ hd.le
  simpa using Finset.sum_le_sum (s := Finset.range k)
    (fun i _ => sub_le_iff_le_add'.mpr (hw i).2)

variable {d : ℝ≥0} {q η : ℝ}

/-- A single finite approximation with simultaneous domination of all moments. -/
theorem stationary_round (hd : 0 < (d : ℝ)) (hq : 0 < q) (he : 0 < η) (hδ : 0 < δ) :
    let X := stationary d q η
    ∃ (P : FiniteLaw) (r : ℝ → ℝ), Measurable r ∧ (Set.range r).Finite ∧
      (∀ x, 0 ≤ r x) ∧ (∀ᵐ w ∂poisson d, r (X w) ≤ X w ∧ X w ≤ r (X w) + δ) ∧
      (∀ f : ℝ → ℝ, (∫ w, f (r (X w)) ∂poisson d) = P.E f) ∧
      ∀ k : ℕ, P.E (fun x => x ^ k) ≤ ∫ w, X w ^ k ∂poisson d := by
  let X := stationary d q η
  have L := inputs_law hd hq he
  have eq := stationary_eq hd hq he
  have b : ∀ᵐ w ∂poisson d, 0 ≤ X w ∧ X w ≤ 1 / η := by
    filter_upwards [eq, L.nonneg, L.bounded hq he] with w ew hn hb
    exact ⟨hn.trans_eq ew.symm, ew.trans_le hb⟩
  obtain ⟨P, r, mr, fr, nr, er, e⟩ := exists_round (stationary_spec hd hq he).1 b hδ
  refine ⟨P, r, mr, fr, nr, er, e, fun k => ?_⟩
  rw [← e]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => pow_nonneg (nr _) k)
  · exact (L.power hq he k).congr (eq.symm.mono fun _ h => congrArg (· ^ k) h)
  · exact er.mono fun _ h => pow_le_pow_left₀ (nr _) h.1 k

/-- Rounding all children by the same map preserves independence and the common
law. The first four conclusions are the hypotheses for fixed-count convolution. -/
theorem rounded_children (hd : 0 < (d : ℝ)) (hq : 0 < q) (he : 0 < η)
    {P : FiniteLaw} {r : ℝ → ℝ} (mr : Measurable r) (fr : (Set.range r).Finite)
    (er : ∀ᵐ w ∂poisson d, r (stationary d q η w) ≤ stationary d q η w ∧
      stationary d q η w ≤ r (stationary d q η w) + δ)
    (e : ∀ f : ℝ → ℝ, (∫ w, f (r (stationary d q η w)) ∂poisson d) = P.E f) :
    let C := (inputs d q η).child
    let Y := fun i w => r (C i w)
    (∀ i, Measurable (Y i)) ∧ iIndepFun Y (poisson d) ∧
      (∀ i, (Set.range (Y i)).Finite) ∧
      (∀ i (f : ℝ → ℝ), (∫ w, f (Y i w) ∂poisson d) = P.E f) ∧
      (Set.range (Function.uncurry Y)).Finite ∧
      (∀ i, IdentDistrib (Y i) (r ∘ stationary d q η) (poisson d) (poisson d)) ∧
      ∀ᵐ w ∂poisson d, ∀ (k : ℕ) (a : ℝ),
        |input C a d k w - input Y a d k w| ≤ k * δ / (d : ℝ) := by
  have S := (root_step d η (stationary_spec hd hq he).1).2
  refine ⟨fun i => mr.comp (S.measurable i), S.iid.comp (fun _ => r) (fun _ => mr),
    fun i => fr.subset (Set.range_comp_subset_range ((inputs d q η).child i) r),
    fun i f => ?_, ?_, fun i => (S.children i).comp mr, input_round_le hd (fun i => ?_)⟩
  · exact ((S.children i).comp (measurable_test mr fr f)).integral_eq.trans (e f)
  · exact fr.subset (Set.range_comp_subset_range (Function.uncurry (inputs d q η).child) r)
  · exact (S.children i).symm.ae_snd (p := fun x => r x ≤ x ∧ x ≤ r x + δ)
      ((measurableSet_le mr measurable_id).inter
        (measurableSet_le measurable_id (mr.add_const δ))) er

end SparseLaw.MessageLaw
