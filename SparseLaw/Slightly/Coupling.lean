module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
public import SparseLaw.Slightly.Labels
public import SparseLaw.Slightly.WeakUpdate
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Two fixed laws have a fixed coupling

Let ν be fixed by the recursion t and ν' by the recursion t', where both recursions read a label with law m
at each vertex. Then there is a coupling π of ν and ν' that is fixed by the joint recursion, in which the
two values at a vertex are computed with the same label (`exists_coupling`).

Let a_n be the conditional mean of f at the root, given all labels, when the boundary is at depth n. For one
recursion E[a_n a_{n+k}] = E[a_n²], since the joint law of the two root values only depends on the smaller
depth. So E(a_{n+k} - a_n)² = E a_{n+k}² - E a_n², and (a_n) is a Cauchy sequence in L². Hence E[a_n a'_n]
converges for all continuous f and f', and the joint law of the two root values with boundaries at depth n
has a weak limit. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly
open Stationary.Tree

variable {Λ : Type} [MeasurableSpace Λ] {m : Measure Λ} [IsProbabilityMeasure m]
  {t t' : Λ × (ℝ≥0∞ × ℝ≥0∞) → ℝ≥0∞} {ν ν' : Measure ℝ≥0∞} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
  {f f' : ℝ≥0∞ → ℝ} {C C' : ℝ}

/-- The conditional mean of f at the root, given the labels. -/
def level (t : Λ × (ℝ≥0∞ × ℝ≥0∞) → ℝ≥0∞) (ν : Measure ℝ≥0∞) (f : ℝ≥0∞ → ℝ) (n : ℕ) (w : Forest Λ) : ℝ :=
  ∫ b, f (run t n (w, b)) ∂envMeasure ν

lemma level_meas (ht : Measurable t) (hf : Measurable f) (n : ℕ) : Measurable (level t ν f n) :=
  (StronglyMeasurable.integral_prod_right (f := fun w b => f (run t n (w, b)))
    (hf.comp (run_meas ht n)).stronglyMeasurable).measurable

omit [MeasurableSpace Λ] in
lemma level_le (hC : ∀ X, |f X| ≤ C) (n : ℕ) (w : Forest Λ) : |level t ν f n w| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := envMeasure ν) (f := fun b => f (run t n (w, b))) (C := C)
    (.of_forall fun b => hC (run t n (w, b)))
  simpa [level] using this

/-- Products of conditional means are integrals against the joint law. -/
lemma level_mul (ht : Measurable t) (ht' : Measurable t') (hf : Measurable f) (hf' : Measurable f')
    (hC : ∀ X, |f X| ≤ C)
    (hC' : ∀ X, |f' X| ≤ C') (n n' : ℕ) : ∫ w, level t ν f n w * level t' ν' f' n' w ∂envMeasure m =
      ∫ z, f z.1 * f' z.2 ∂Joint m t t' ν ν' n n' := by
  have r := runs_meas t t' ht ht' n n'
  have g : Measurable fun z : ℝ≥0∞ × ℝ≥0∞ => f z.1 * f' z.2 :=
      (hf.comp measurable_fst).mul (hf'.comp measurable_snd)
  have i : Integrable (fun w : Forest Λ × (Forest ℝ≥0∞ × Forest ℝ≥0∞) => f (run t n (w.1,
      w.2.1)) * f' (run t' n' (w.1, w.2.2)))
      (triple m ν ν') := by
    refine .of_bound (g.comp r).aestronglyMeasurable (C*C') (.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hC _) (hC' _) (abs_nonneg _) ((abs_nonneg _).trans (hC 0))
  rw [Joint, integral_map r.aemeasurable g.aestronglyMeasurable, triple, integral_prod _ i]
  exact integral_congr_ae (.of_forall fun w => (integral_prod_mul (μ := envMeasure ν) (ν := envMeasure ν')
    (fun b => f (run t n (w, b))) fun b => f' (run t' n' (w, b))).symm)

/-- For one recursion the joint law depends on the smaller depth only. -/
lemma joint_diag (ht : Measurable t) (fix : (m.prod (ν.prod ν)).map t = ν) (n k : ℕ) :
    Joint m t t ν ν n (n+k) = Joint m t t ν ν n n := by
  induction n with
  | zero => rw [joint_zero m t t ν ν ht fix, joint_zero m t t ν ν ht fix]
  | succ n ih => rw [Nat.add_right_comm, joint_succ m t t ν ν ht ht, joint_succ m t t ν ν ht ht, ih]

section energy
variable (ht : Measurable t) (hf : Measurable f) (hC : ∀ X, |f X| ≤ C)
include ht hf hC

private lemma level_int (n k : ℕ) : Integrable (fun w => level t ν f n w * level t ν f k w)
    (envMeasure m) := by
  refine .of_bound ((level_meas ht hf n).mul (level_meas ht hf k)).aestronglyMeasurable (C*C)
      (.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (level_le hC _ _) (level_le hC _ _) (abs_nonneg _) ((abs_nonneg _).trans (hC 0))

/-- The increments are orthogonal. -/
private lemma increment (fix : (m.prod (ν.prod ν)).map t = ν) (n k : ℕ) :
    ∫ w, (level t ν f (n+k) w - level t ν f n w)^2 ∂envMeasure m =
      ∫ w, level t ν f (n+k) w * level t ν f
          (n+k) w ∂envMeasure m - ∫ w, level t ν f n w * level t ν f n w ∂envMeasure m := by
  have i a b := level_int (m := m) (ν := ν) ht hf hC a b
  have e : ∫ w, level t ν f n w * level t ν f (n+k) w ∂envMeasure m =
      ∫ w, level t ν f n w * level t ν f n w ∂envMeasure m := by
    rw [level_mul ht ht hf hf hC hC, level_mul ht ht hf hf hC hC, joint_diag ht fix]
  have s : (fun w => (level t ν f (n+k) w - level t ν f n w)^2) = fun w => level t ν f (n+k) w * level t ν f
      (n+k) w -
      2 * (level t ν f n w * level t ν f (n+k) w) + level t ν f n w * level t ν f n w := by funext w; ring
  have j : Integrable (fun w => level t ν f (n+k) w * level t ν f (n+k) w - 2 * (level t ν f n w *
      level t ν f (n+k) w))
      (envMeasure m) := (i _ _).sub ((i _ _).const_mul 2)
  rw [s, integral_add j (i _ _), integral_sub (i _ _) ((i _ _).const_mul 2), integral_const_mul, e]
  ring

/-- The conditional means are a Cauchy sequence. -/
private lemma level_cauchy (fix : (m.prod (ν.prod ν)).map t = ν) : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ n k, ∫ w, |level t ν f (n+k) w - level t ν f n w| ∂envMeasure m ≤ e n := by
  set I : ℕ → ℝ := fun n => ∫ w, level t ν f n w * level t ν f n w ∂envMeasure m with hI
  have inc n k := increment (m := m) ht hf hC fix n k
  have mono : Monotone I := monotone_nat_of_le_succ fun n => by
    have : 0 ≤ ∫ w, (level t ν f (n+1) w - level t ν f n w)^2 ∂envMeasure m :=
        integral_nonneg fun w => sq_nonneg _
    rw [inc] at this
    exact sub_nonneg.1 this
  have bdd : BddAbove (range I) := by
    refine ⟨C*C, forall_mem_range.2 fun n => ?_⟩
    refine (integral_mono (level_int ht hf hC n n) (integrable_const (C*C)) fun w => ?_).trans (by simp)
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul (level_le hC _ _) (level_le hC _ _) (abs_nonneg _) ((abs_nonneg _).trans (hC 0)))
  have L := tendsto_atTop_ciSup mono bdd
  refine ⟨fun n => √((⨆ n, I n) - I n), ?_, fun n k => Real.le_sqrt_of_sq_le ?_⟩
  · have := (L.const_sub (⨆ n, I n)).sqrt
    rwa [sub_self, Real.sqrt_zero] at this
  · set g := fun w => level t ν f (n+k) w - level t ν f n w
    have mg : Measurable g := (level_meas ht hf _).sub (level_meas ht hf _)
    have bg w : |g w| ≤ C + C := (abs_sub _ _).trans (add_le_add (level_le hC _ _) (level_le hC _ _))
    have i1 : Integrable (fun w => |g w|) (envMeasure m) :=
        .of_bound mg.aestronglyMeasurable.norm (C+C) (.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_abs]; exact bg w)
    have i2 : Integrable (fun w => g w^2) (envMeasure m) :=
        .of_bound (mg.pow_const 2).aestronglyMeasurable ((C+C)^2)
      (.of_forall fun w => by rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bg w) 2)
    set A := ∫ w, |g w| ∂envMeasure m
    have p : 0 ≤ ∫ w, (|g w| - A)^2 ∂envMeasure m := integral_nonneg fun w => sq_nonneg _
    have s : (fun w => (|g w| - A)^2) = fun w => g w^2 - 2*A*|g w| + A^2 := by
        funext w; rw [← sq_abs (g w)]; ring
    have i3 : Integrable (fun w => g w^2 - 2*A*|g w|) (envMeasure m) := i2.sub (i1.const_mul _)
    rw [s, integral_add i3 (integrable_const _), integral_sub i2 (i1.const_mul _), integral_const_mul] at p
    rw [integral_const, probReal_univ, one_smul] at p
    have e : ∫ w, g w^2 ∂envMeasure m = I (n+k) - I n := inc n k
    have p' : 0 ≤ ∫ w, g w^2 ∂envMeasure m - 2*A*A + A^2 := p
    have := le_ciSup bdd (n+k)
    rw [e] at p'
    change A^2 ≤ _
    linarith

end energy

/-- The integrals of products converge. -/
lemma joint_converges (ht : Measurable t) (ht' : Measurable t') (hf : Measurable f) (hf' : Measurable f')
    (hC : ∀ X, |f X| ≤ C)
    (hC' : ∀ X, |f' X| ≤ C') (fix : (m.prod (ν.prod ν)).map t = ν)
        (fix' : (m.prod (ν'.prod ν')).map t' = ν') :
    ∃ l, Tendsto (fun n => ∫ z, f z.1 * f' z.2 ∂Joint m t t' ν ν' n n) atTop (𝓝 l) := by
  obtain ⟨e, he, B⟩ := level_cauchy ht hf hC fix
  obtain ⟨e', he', B'⟩ := level_cauchy ht' hf' hC' fix'
  refine cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_tendsto_0' (fun n => C' * e n + C * e' n) (fun n k hk => ?_)
    (by simpa using (he.const_mul C').add (he'.const_mul C)))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  have ma n := level_meas (ν := ν) ht hf n
  have ma' n := level_meas (ν := ν') ht' hf' n
  have c0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have c0' : 0 ≤ C' := (abs_nonneg _).trans (hC' 0)
  have i n : Integrable (fun w => level t ν f n w * level t' ν' f' n w) (envMeasure m) := by
    refine .of_bound ((ma n).mul (ma' n)).aestronglyMeasurable (C*C') (.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (level_le hC _ _) (level_le hC' _ _) (abs_nonneg _) c0
  have j : Integrable (fun w => |level t ν f (n+k) w - level t ν f n w|) (envMeasure m) :=
    .of_bound ((ma _).sub (ma _)).aestronglyMeasurable.norm (C+C) (.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans
          (add_le_add (level_le hC _ _) (level_le hC _ _)))
  have j' : Integrable (fun w => |level t' ν' f' (n+k) w - level t' ν' f' n w|) (envMeasure m) :=
    .of_bound ((ma' _).sub (ma' _)).aestronglyMeasurable.norm (C'+C') (.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans
          (add_le_add (level_le hC' _ _) (level_le hC' _ _)))
  rw [← level_mul ht ht' hf hf' hC hC', ← level_mul ht ht' hf hf' hC hC', Real.dist_eq,
      ← integral_sub (i _) (i _)]
  refine (abs_integral_le_integral_abs).trans
      ((integral_mono ((i _).sub (i _)).abs ((j.const_mul C').add (j'.const_mul C))
    fun w => ?_).trans ?_)
  · have a := level_le (t := t) (ν := ν) hC n w
    have b := level_le (t := t') (ν := ν') hC' (n+k) w
    change |level t ν f n w * level t' ν' f' n w - level t ν f (n+k) w * level t' ν' f' (n+k) w| ≤ _
    rw [show level t ν f n w * level t' ν' f' n w - level t ν f (n+k) w * level t' ν' f' (n+k) w =
      -((level t ν f (n+k) w - level t ν f n w) * level t' ν' f' (n+k) w + level t ν f n w *
          (level t' ν' f' (n+k) w -
        level t' ν' f' n w)) by ring, abs_neg]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right b (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right a (abs_nonneg _)
  · refine (integral_add (j.const_mul _) (j'.const_mul _)).le.trans ?_
    rw [integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (B n k) c0') (mul_le_mul_of_nonneg_left (B' n k) c0)

/-! ### The limit -/

variable (ht : Measurable t) (ht' : Measurable t')
include ht ht'

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] in
/-- The joint recursion is weakly continuous. -/
lemma joint_limit_ae (ct : ∀ l, ∀ᵐ z ∂ν.prod ν, ContinuousAt (fun w => t (l,w)) z)
    (ct' : ∀ l, ∀ᵐ z ∂ν'.prod ν', ContinuousAt (fun w => t' (l,w)) z)
    {π : ℕ → ProbabilityMeasure (ℝ≥0∞ × ℝ≥0∞)} {ρ : ProbabilityMeasure (ℝ≥0∞ × ℝ≥0∞)}
    (h : Tendsto π atTop (𝓝 ρ))
    (a : (ρ : Measure (ℝ≥0∞ × ℝ≥0∞)).map Prod.fst = ν)
    (b : (ρ : Measure (ℝ≥0∞ × ℝ≥0∞)).map Prod.snd = ν')
    {F : ℝ≥0∞ × ℝ≥0∞ → ℝ} (hF : Continuous F) :
    Tendsto (fun n => ∫ z, F z ∂joint m t t' (π n)) atTop (𝓝 (∫ z, F z ∂joint m t t' ρ)) := by
  obtain ⟨C, hC⟩ := (isCompact_range hF).isBounded.exists_norm_le
  have hC z : ‖F z‖ ≤ C := hC _ ⟨z, rfl⟩
  have J := joint_meas t t' ht ht'
  let H : Λ → (ℝ≥0∞ × ℝ≥0∞) × (ℝ≥0∞ × ℝ≥0∞) → ℝ :=
      fun l z => F (t (l, (z.1.1, z.2.1)), t' (l, (z.1.2, z.2.2)))
  have mH : Measurable fun z : Λ × ((ℝ≥0∞ × ℝ≥0∞) × (ℝ≥0∞ × ℝ≥0∞)) => H z.1 z.2 := hF.measurable.comp J
  have e (σ : ProbabilityMeasure (ℝ≥0∞ × ℝ≥0∞)) : ∫ z, F z ∂joint m t t' σ =
      ∫ l, (∫ z, H l z ∂(σ : Measure (ℝ≥0∞ × ℝ≥0∞)).prod (σ : Measure (ℝ≥0∞ × ℝ≥0∞))) ∂m := by
    rw [joint, integral_map J.aemeasurable hF.aestronglyMeasurable]
    exact integral_prod (fun z : Λ × ((ℝ≥0∞ × ℝ≥0∞) × (ℝ≥0∞ × ℝ≥0∞)) => H z.1 z.2)
        (.of_bound mH.aestronglyMeasurable C
      (.of_forall fun z => hC _))
  simp only [e]
  refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => ?_) (integrable_const C)
      (fun n => .of_forall fun l => ?_)
    (.of_forall fun l => ?_)
  · exact (StronglyMeasurable.integral_prod_right (f := H) mH.stronglyMeasurable).aestronglyMeasurable
  · have := norm_integral_le_of_norm_le_const
      (μ := (π n : Measure (ℝ≥0∞ × ℝ≥0∞)).prod (π n : Measure (ℝ≥0∞ × ℝ≥0∞)))
      (C := C) (f := H l) (.of_forall fun b => hC _)
    simpa using this
  · have R : MeasurePreserving Prod.fst (ρ : Measure (ℝ≥0∞ × ℝ≥0∞)) ν := ⟨measurable_fst,a⟩
    have S : MeasurePreserving Prod.snd (ρ : Measure (ℝ≥0∞ × ℝ≥0∞)) ν' := ⟨measurable_snd,b⟩
    let f := fun z : (ℝ≥0∞ × ℝ≥0∞) × (ℝ≥0∞ × ℝ≥0∞) =>
      (t (l, (z.1.1,z.2.1)),t' (l, (z.1.2,z.2.2)))
    have M : Measurable f := J.comp measurable_prodMk_left
    refine shared_update h M ?_ hF
    filter_upwards [(R.prod R).quasiMeasurePreserving.ae (ct l),
      (S.prod S).quasiMeasurePreserving.ae (ct' l)] with z i j
    have p : ContinuousAt (Prod.map Prod.fst Prod.fst) z := by fun_prop
    have q : ContinuousAt (Prod.map Prod.snd Prod.snd) z := by fun_prop
    exact (i.comp p).prodMk (j.comp q)

/-- **Two fixed laws have a fixed coupling.** -/
theorem exists_coupling_ae (ct : ∀ l, ∀ᵐ z ∂ν.prod ν, ContinuousAt (fun w => t (l,w)) z)
    (ct' : ∀ l, ∀ᵐ z ∂ν'.prod ν', ContinuousAt (fun w => t' (l,w)) z)
    (fix : (m.prod (ν.prod ν)).map t = ν) (fix' : (m.prod (ν'.prod ν')).map t' = ν') :
    ∃ π : Measure (ℝ≥0∞ × ℝ≥0∞), IsProbabilityMeasure π ∧ π.map Prod.fst = ν ∧ π.map Prod.snd =
        ν' ∧ joint m t t' π = π := by
  have pr n : IsProbabilityMeasure (Joint m t t' ν ν' n n) :=
    (Measure.isProbabilityMeasure_map_iff (runs_meas t t' ht ht' n n).aemeasurable).2 inferInstance
  let P : ℕ → ProbabilityMeasure (ℝ≥0∞ × ℝ≥0∞) := fun n => ⟨Joint m t t' ν ν' n n, pr n⟩
  obtain ⟨R, φ, hφ, h⟩ := CompactSpace.tendsto_subseq P
  have lim {F : ℝ≥0∞ × ℝ≥0∞ → ℝ} (hF : Continuous F) :
      Tendsto (fun n => ∫ z, F z ∂Joint m t t' ν ν' (φ n) (φ n)) atTop
          (𝓝 (∫ z, F z ∂(R : Measure (ℝ≥0∞ × ℝ≥0∞)))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h (BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩)
  have a := measurePreserving_fst (μ := envMeasure ν) (ν := envMeasure ν')
  have b := measurePreserving_snd (μ := envMeasure ν) (ν := envMeasure ν')
  have m1 n : (Joint m t t' ν ν' n n).map Prod.fst = ν := by
    have p : MeasurePreserving (run t n) ((envMeasure m).prod (envMeasure ν)) ν :=
        ⟨run_meas ht n, run_law m t ν ht fix n⟩
    rw [Joint, Measure.map_map measurable_fst (runs_meas t t' ht ht' n n)]
    exact (p.comp ((MeasurePreserving.id (envMeasure m)).prod a)).map_eq
  have m2 n : (Joint m t t' ν ν' n n).map Prod.snd = ν' := by
    have p : MeasurePreserving (run t' n) ((envMeasure m).prod (envMeasure ν')) ν' :=
        ⟨run_meas ht' n, run_law m t' ν' ht' fix' n⟩
    rw [Joint, Measure.map_map measurable_snd (runs_meas t t' ht ht' n n)]
    exact (p.comp ((MeasurePreserving.id (envMeasure m)).prod b)).map_eq
  have aR : (R : Measure (ℝ≥0∞ × ℝ≥0∞)).map Prod.fst = ν := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
    refine tendsto_nhds_unique (lim (f.continuous.comp continuous_fst)) (tendsto_const_nhds.congr fun n => ?_)
    refine (congrArg (fun q => ∫ x, f x ∂q) (m1 (φ n))).symm.trans ?_
    rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
  have bR : (R : Measure (ℝ≥0∞ × ℝ≥0∞)).map Prod.snd = ν' := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
    refine tendsto_nhds_unique (lim (f.continuous.comp continuous_snd)) (tendsto_const_nhds.congr fun n => ?_)
    refine (congrArg (fun q => ∫ x, f x ∂q) (m2 (φ n))).symm.trans ?_
    rw [integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
  refine ⟨R, inferInstance, aR, bR, ?_⟩
  · have pj : IsProbabilityMeasure (joint m t t' R) :=
      (Measure.isProbabilityMeasure_map_iff (joint_meas t t' ht ht').aemeasurable).2 inferInstance
    refine Measure.ext_of_integral_mul_boundedContinuousFunction fun f g => ?_
    have c : Continuous fun z : ℝ≥0∞ × ℝ≥0∞ => f z.1 * g z.2 :=
      (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)
    obtain ⟨l, hl⟩ := joint_converges (m := m) (ν := ν)
        (ν' := ν') ht ht' f.continuous.measurable g.continuous.measurable
      (fun X => f.norm_coe_le_norm X) (fun X => g.norm_coe_le_norm X) fix fix'
    rw [tendsto_nhds_unique (lim c) (hl.comp hφ.tendsto_atTop)]
    refine tendsto_nhds_unique (joint_limit_ae ht ht' ct ct' h aR bR c) ?_
    refine (((hl.comp (tendsto_add_atTop_nat 1))).comp hφ.tendsto_atTop).congr fun n => ?_
    simp only [Function.comp_apply, joint_succ m t t' ν ν' ht ht']
    rfl

theorem exists_coupling (ct : ∀ l, Continuous fun z => t (l, z)) (ct' : ∀ l, Continuous fun z => t' (l, z))
    (fix : (m.prod (ν.prod ν)).map t = ν) (fix' : (m.prod (ν'.prod ν')).map t' = ν') :
    ∃ π : Measure (ℝ≥0∞ × ℝ≥0∞), IsProbabilityMeasure π ∧ π.map Prod.fst = ν ∧ π.map Prod.snd =
        ν' ∧ joint m t t' π = π := by
  exact exists_coupling_ae ht ht' (fun l => .of_forall fun _ => (ct l).continuousAt)
    (fun l => .of_forall fun _ => (ct' l).continuousAt) fix fix'

end SparseLaw.Slightly
