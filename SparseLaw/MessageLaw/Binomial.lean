module

public import SparseLaw.MessageLaw.Lists
public import SparseLaw.MessageLaw.Count
public import SparseLaw.Tree.Mixture

@[expose] public section


/-! Exact count expansion and independent mark representation of a homogeneous list. -/

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

noncomputable section
namespace SparseLaw.MessageLaw.ListParams
open FiniteLaw PoissonMoments

private def mass (p : ℝ) (m k : ℕ) : ℝ :=
  m.choose k * p^k * (1-p)^(m-k)

private lemma pascal_sum (p : ℝ) (m : ℕ) (F : ℕ → ℝ) :
    ∑ k ∈ range (m+2), mass p (m+1) k * F k =
      (1-p) * ∑ k ∈ range (m+1), mass p m k * F k +
      p * ∑ k ∈ range (m+1), mass p m k * F (k+1) := by
  have step (k : ℕ) : mass p (m+1) (k+1) =
      (1-p) * mass p m (k+1) + p * mass p m k := by
    unfold mass
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right, pow_succ]
    by_cases h : k < m
    · rw [show m-k = m-(k+1)+1 by omega, pow_succ]
      ring
    · rw [Nat.choose_eq_zero_of_lt (show m < k+1 by omega)]
      simp
      ring
  rw [sum_range_succ', sum_range_succ' (fun k => mass p m k * F k)]
  simp only [step, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  rw [sum_range_succ (fun k => mass p m (k+1) * F (k+1))]
  simp [mass, pow_succ]
  ring

private lemma expand_mix (A B : FiniteLaw) (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (m : ℕ) (f : ℝ → ℝ) :
    (A + m • (FiniteLaw.mix 0 B p hp)).E f =
      ∑ k ∈ range (m+1), mass p m k * (A + k • B).E f := by
  induction m generalizing f with
  | zero => simp [mass]
  | succ m ih =>
    rw [succ_nsmul, ← add_assoc, E_add, pascal_sum]
    simp only [E_mix, E_zero, add_zero, FiniteLaw.add, FiniteLaw.mul]
    rw [ih, ih]
    simp only [succ_nsmul, ← add_assoc, E_add]

variable {n : ℕ} (L : ListParams n) {d : ℝ≥0}

/-- Condition the homogeneous list on the number of retained slots. -/
theorem E_list_binomial (hd : L.d = (d : ℝ)) (P : FiniteLaw) (f : ℝ → ℝ) :
    (L.list (fun _ => P)).E f =
      ∑ k ∈ range (n+1), binWeight d n k *
        (atom L.v L.hv + k • P.map (· / L.d) (fun _ hx => div_nonneg hx L.hd.le)).E f := by
  unfold list slot
  rw [sum_const, card_univ, Fintype.card_fin, expand_mix]
  simp only [mass, binWeight, ← hd]

variable {Ω : Type*}

private lemma input_finite (Y : ℕ → Ω → ℝ) (h : ∀ i, (Set.range (Y i)).Finite)
    (v d : ℝ) (k : ℕ) : (Set.range (input Y v d k)).Finite := by
  induction k with
  | zero =>
    refine (Set.finite_singleton v).subset ?_
    rintro _ ⟨w, rfl⟩
    simp [input]
  | succ k ih =>
    refine ((ih.prod (h k)).image (fun z => z.1 + z.2 / d)).subset ?_
    rintro _ ⟨w, rfl⟩
    exact ⟨(input Y v d k w, Y k w), ⟨⟨w, rfl⟩, ⟨w, rfl⟩⟩,
      by simp [input, sum_range_succ, add_div, add_assoc]⟩

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Evaluate the fixed-count convolution on independent finite-valued marks. -/
theorem E_nsmul_input (hd : L.d = (d : ℝ)) (P : FiniteLaw) (Y : ℕ → Ω → ℝ)
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y μ)
    (hfin : ∀ i, (Set.range (Y i)).Finite)
    (hY : ∀ i (g : ℝ → ℝ), (∫ w, g (Y i w) ∂μ) = P.E g)
    (k : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    (atom L.v L.hv + k • P.map (· / L.d) (fun _ hx => div_nonneg hx L.hd.le)).E f =
      ∫ w, f (input Y L.v d k w) ∂μ := by
  induction k generalizing f with
  | zero => simp [input]
  | succ k ih =>
    let X := input Y L.v d k
    have mx : Measurable X := by unfold X input; fun_prop
    have ind : IndepFun X (Y k) μ := by
      have h := hi.indepFun_finsetSum_of_notMem hm (s := range k) (i := k) (by simp)
      simpa [Function.comp_def, X, input, sum_apply] using!
        h.comp (show Measurable (fun x : ℝ => L.v + x / d) by fun_prop) measurable_id
    let g : ℝ × ℝ → ℝ := fun z => f (z.1 + z.2 / L.d)
    have mg : Measurable g := by unfold g; fun_prop
    have eq := (indepFun_iff_map_prod_eq_prod_map_map mx.aemeasurable
      (hm k).aemeasurable).mp ind
    have ig : Integrable g ((μ.map X).prod (μ.map (Y k))) := by
      rw [← eq, integrable_map_measure mg.aestronglyMeasurable
        (mx.prodMk (hm k)).aemeasurable]
      obtain ⟨C, hC⟩ := (((input_finite Y hfin L.v d k).prod (hfin k)).image
        (fun z => ‖g z‖)).bddAbove
      exact Integrable.of_bound (mg.comp (mx.prodMk (hm k))).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun w =>
          hC ⟨(X w, Y k w), ⟨⟨w, rfl⟩, ⟨w, rfl⟩⟩, rfl⟩)
    have mE : Measurable (fun x => P.E (fun y => g (x,y))) := by
      obtain ⟨ι, _, a, b, _, _, _, r⟩ := P.rep
      simp only [r]
      fun_prop
    rw [succ_nsmul, ← add_assoc, E_add]
    simp only [E_map]
    rw [ih _ mE]
    have he (x : ℝ) : P.E (fun y => g (x,y)) = ∫ y, g (x,y) ∂μ.map (Y k) := by
      rw [integral_map (hm k).aemeasurable
        (show Measurable (fun y => g (x,y)) by fun_prop).aestronglyMeasurable]
      exact (hY k (fun y => g (x,y))).symm
    rw [← integral_map mx.aemeasurable mE.aestronglyMeasurable]
    simp only [he]
    rw [← integral_prod g ig, ← eq, integral_map (mx.prodMk (hm k)).aemeasurable
      mg.aestronglyMeasurable]
    simp [X, g, hd, input, sum_range_succ, add_div, add_assoc]

end SparseLaw.MessageLaw.ListParams
