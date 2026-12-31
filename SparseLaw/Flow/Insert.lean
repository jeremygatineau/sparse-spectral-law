module

public import SparseLaw.Flow.Env

@[expose] public section


/-! Poisson insertion for arbitrary measurable edge tests. Deletion leaves an iid
list independent of the child removed. At count n+1 each of the n+1 cuts thus
has the same law, and size bias restores the ordinary Poisson law. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Flow
open Stationary.Tree PoissonMoments
variable {d : ℝ≥0}

lemma split_list (d : ℝ≥0) (i : ℕ) : MeasurePreserving
    (fun z : ℕ → Env => (z ∘ skip i, z i)) (lists d) ((lists d).prod (poisson d)) := by
  have h : Function.Injective (skip i) := by
    intro j k e
    unfold skip at e
    split_ifs at e <;> omega
  have ind : IndepFun (readAt (skip i)) (fun z : ℕ → Env => z i) (lists d) :=
    (indep_readAt (poisson d) (f := skip i) (g := fun _ => i)
      (by intros; unfold skip; split <;> omega)).comp measurable_id (measurable_pi_apply 0)
  refine ⟨(measurable_readAt _).prodMk (measurable_pi_apply _), ?_⟩
  exact ((indepFun_iff_map_prod_eq_prod_map_map (measurable_readAt _).aemeasurable
    (measurable_pi_apply _).aemeasurable).mp ind).trans
    (congrArg₂ Measure.prod (readAt_preserving _ h).map_eq (infinitePi_eval _ i))

lemma measurable_incident {R : Type} [AddCommMonoid R] [MeasurableSpace R] [MeasurableAdd₂ R]
    {f : Edge → R} (mf : Measurable f) : Measurable (incident f) := by
  have h : Measurable (fun p : ℕ × Star => ∑ i ∈ Finset.range p.1, f (cut p.2 i)) :=
    measurable_from_prod_countable_right fun n =>
      Finset.measurable_fun_sum (f := fun i w => f (cut w i)) (Finset.range n)
        fun i _ => mf.comp (measurable_cut i)
  exact h.comp ((measurable_fst.comp measurable_fst).prodMk measurable_id)

private lemma size_bias (d : ℝ≥0) (n : ℕ) :
    (↑(n+1 : ℕ) : ℝ≥0∞) * poissonMeasure d {n+1} =
      ENNReal.ofReal d * poissonMeasure d {n} := by
  rw [poissonMeasure_singleton_eq, poissonMeasure_singleton_eq, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [poissonWeight, Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

lemma lintegral_roots {g : Star → ℝ≥0∞} (mg : Measurable g) (d : ℝ≥0) :
    (∫⁻ w, g w ∂roots d) = ∫⁻ v, ∑' n, (∫⁻ z, g ((n,z),v) ∂lists d) *
      poissonMeasure d {n} ∂sides d := by
  rw [lintegral_prod_symm _ mg.aemeasurable]
  apply lintegral_congr
  intro v
  unfold sides
  rw [lintegral_prod (fun x : Side => g (x,v)) (by fun_prop),
    lintegral_countable']

/-- Count a distinguished neighbour, retaining its index. In the independent
pair of cut environments, the lost index is uniform among all insertion slots. -/
theorem lintegral_marked (f : ℕ → Edge → ℝ≥0∞) (mf : ∀ i, Measurable (f i)) (d : ℝ≥0) :
    (∫⁻ w, ∑ i ∈ Finset.range w.1.1, f i (cut w i) ∂roots d) = ENNReal.ofReal d *
      ∫⁻ w, (∑ i ∈ Finset.range (w.1.1+1), ∫⁻ y, f i (pack w,y) ∂poisson d) /
        (↑(w.1.1+1 : ℕ) : ℝ≥0∞) ∂roots d := by
  let g := fun (i : ℕ) (w : Star) => ∫⁻ y, f i (pack w,y) ∂poisson d
  have mg (i) : Measurable (g i) := Measurable.lintegral_prod_right'
    (f := fun p : Star × Env => f i (pack p.1, p.2)) (by fun_prop)
  have m (h : ℕ → Star → ℝ≥0∞) (mh : ∀ i, Measurable (h i)) (k : Star → ℕ)
      (mk : Measurable k) : Measurable (fun w => ∑ i ∈ Finset.range (k w), h i w) := by
    have a : Measurable (fun z : ℕ × Star => ∑ i ∈ Finset.range z.1, h i z.2) :=
      measurable_from_prod_countable_right fun n =>
        Finset.measurable_fun_sum (f := h) (Finset.range n) fun i _ => mh i
    exact a.comp (mk.prodMk measurable_id)
  have mL := m (fun i w => f i (cut w i)) (fun i => (mf i).comp (measurable_cut i))
    (fun w => w.1.1) (by fun_prop)
  have mR : Measurable (fun w : Star => (∑ i ∈ Finset.range (w.1.1+1), g i w) /
      (↑(w.1.1+1 : ℕ) : ℝ≥0∞)) := (m g mg (fun w => w.1.1+1) (by fun_prop)).div
    (show Measurable (fun w : Star => (↑(w.1.1+1 : ℕ) : ℝ≥0∞)) by fun_prop)
  change _ = ENNReal.ofReal d * ∫⁻ w, (∑ i ∈ Finset.range (w.1.1+1), g i w) / (↑(w.1.1+1 : ℕ) : ℝ≥0∞) ∂roots d
  rw [lintegral_roots mL,lintegral_roots mR,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro v
  rw [tsum_eq_zero_add' CompleteLattice.summable, ← ENNReal.tsum_mul_left]
  simp only [Finset.range_zero, Finset.sum_empty, lintegral_zero, zero_mul, zero_add]
  refine tsum_congr fun n => ?_
  have E (i : ℕ) : (∫⁻ z, f i (cut ((n+1,z),v) i) ∂lists d) =
      ∫⁻ z, g i ((n,z),v) ∂lists d := by
    let F := fun p : (ℕ → Env) × Env => f i (pack ((n,p.1),v),p.2)
    have mF : Measurable F := by unfold F; fun_prop
    exact ((split_list d i).lintegral_comp mF).trans (lintegral_prod F mF.aemeasurable)
  have M i : Measurable (fun z => g i ((n,z),v)) := (mg i).comp (by fun_prop)
  rw [lintegral_finsetSum (f := fun i z => f i (cut ((n+1,z),v) i)) _ (fun i _ => by fun_prop),
    Finset.sum_congr rfl (fun i _ => E i), ← lintegral_finsetSum _ (fun i _ => M i)]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ (Finset.measurable_fun_sum _ (fun i _ => M i)),
    mul_left_comm (ENNReal.ofReal _), ← size_bias, ← mul_assoc _ (↑(n+1 : ℕ) : ℝ≥0∞),
    mul_assoc _ _ (↑(n+1 : ℕ) : ℝ≥0∞), ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

/-- Outgoing edge counting has intensity d and two independent ordinary sides. -/
theorem lintegral_incident {f : Edge → ℝ≥0∞} (mf : Measurable f) (d : ℝ≥0) :
    (∫⁻ w, incident f w ∂roots d) = ENNReal.ofReal d * ∫⁻ e, f e ∂edges d := by
  unfold incident
  rw [lintegral_marked (fun _ => f) (fun _ => mf),lintegral_prod _ mf.aemeasurable,
    ← (pack_preserving d).lintegral_comp mf.lintegral_prod_right']
  congr 1
  apply lintegral_congr
  intro w
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,mul_comm,div_eq_mul_inv,mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp),mul_one]

end SparseLaw.Flow
