module

public import SparseLaw.Slope.LogCompare

@[expose] public section


/-! # Replacing the positive inputs, one at a time

The zero atom is held fixed. Adding the other marks cannot increase
the log displacement. At a given count the error is linear in that
count. Poisson averaging therefore costs only the first moment.
-/
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert
open PoissonLaw Survival

def Close (μ ν : Measure ℝ) (ε : ℝ) : Prop :=
  ∀ {K : ℝ}, 0 ≤ K → ∀ f : ℝ → ℝ, Measurable f → (∀ x ≥ 0, |f x| ≤ K) →
    (∀ e ≥ 0, ∀ x y, Rel e x y → |f x-f y| ≤ K*e) →
      |(∫ x, f x ∂μ) - ∫ y, f y ∂ν| ≤ K*ε

variable {μ ν μ' ν' : Measure ℝ} {ε ε' K : ℝ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']

lemma Close.prod (h : Close μ ν ε) (j : Close μ' ν' ε')
    (m : ∀ᵐ x ∂μ, 0 ≤ x) (n : ∀ᵐ x ∂ν, 0 ≤ x)
    (m' : ∀ᵐ x ∂μ', 0 ≤ x) (n' : ∀ᵐ x ∂ν', 0 ≤ x)
    (k : 0 ≤ K) {f : ℝ × ℝ → ℝ} (mf : Measurable f)
    (a : ∀ z, 0 ≤ z.1 → 0 ≤ z.2 → |f z| ≤ K)
    (l : ∀ e ≥ 0, ∀ x y : ℝ × ℝ, Rel e x.1 y.1 → Rel e x.2 y.2 → |f x-f y| ≤ K*e) :
    |(∫ x, f x ∂μ.prod μ') - ∫ x, f x ∂ν.prod ν'| ≤ K*(ε+ε') := by
  have i {α β : Measure ℝ} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
      (p : ∀ᵐ x ∂α, 0 ≤ x) (q : ∀ᵐ x ∂β, 0 ≤ x) : Integrable f (α.prod β) := by
    refine .of_bound mf.aestronglyMeasurable K ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae p,
      Measure.quasiMeasurePreserving_snd.ae q] with z u v using a z u v
  rw [mul_add]
  refine (abs_sub_le _ (∫ z, f z ∂ν.prod μ') _).trans (add_le_add ?_ ?_)
  · rw [integral_prod_symm _ (i m m'),integral_prod_symm _ (i n m'),
      ← integral_sub (i m m').integral_prod_right (i n m').integral_prod_right,← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := K*ε) ?_).trans_eq (by simp)
    filter_upwards [m'] with y hy
    exact h k (fun x => f (x,y)) (by fun_prop) (fun x hx => a _ hx hy)
      (fun e he x z w => l _ he (x,y) (z,y) w (Rel.refl he hy))
  · rw [integral_prod _ (i n m'),integral_prod _ (i n n'),
      ← integral_sub (i n m').integral_prod_left (i n n').integral_prod_left,← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := K*ε') ?_).trans_eq (by simp)
    filter_upwards [n] with x hx
    exact j k (fun y => f (x,y)) (by fun_prop) (fun y hy => a _ hx hy)
      (fun e he y z w => l _ he (x,y) (x,z) (Rel.refl he hx) w)

def sumLaw (d : ℝ≥0) (a : RealLaw) (n : ℕ) := (iidLaw a).map (inputSum d 0 n)
instance (d : ℝ≥0) (a : RealLaw) (n : ℕ) : IsProbabilityMeasure (sumLaw d a n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_inputSum _ _ _).aemeasurable).mpr inferInstance

lemma sumLaw_succ (d : ℝ≥0) (a : RealLaw) (n : ℕ) :
    sumLaw d a (n+1) = ((sumLaw d a n).prod a.law).map (fun p => p.1+p.2/(d:ℝ)) := by
  have h := (indep_coordinates_of_map (fun _ : ℕ => a.law) measurable_id Measure.map_id
    ).indepFun_finsetSum_of_notMem (fun i => measurable_pi_apply i) (show n ∉ Finset.range n by simp)
  have hi : IndepFun (inputSum d 0 n) (fun z => z n) (iidLaw a) := by
    change IndepFun (fun w => inputSum d 0 n w) (fun z => z n) (iidLaw a)
    simpa [Function.comp_def,inputSum,PoissonMoments.input,Finset.sum_apply,iidLaw] using!
      h.comp (show Measurable (fun u : ℝ => 0 + u / d) by fun_prop) measurable_id
  have eq := (indepFun_iff_map_prod_eq_prod_map_map (measurable_inputSum d 0 n).aemeasurable
    (measurable_pi_apply n).aemeasurable).mp hi
  rw [show (iidLaw a).map (fun z => z n) = a.law from infinitePi_eval _ n] at eq
  rw [sumLaw,sumLaw,← eq,Measure.map_map (by fun_prop)
    ((measurable_inputSum d 0 n).prodMk (measurable_pi_apply n))]
  congr 1
  ext w
  simp [inputSum,PoissonMoments.input,Finset.sum_range_succ,add_div]

lemma sumLaw_nn (d : ℝ≥0) {a : RealLaw} (ha : ∀ᵐ x ∂a.law, 0 ≤ x) (n : ℕ) :
    ∀ᵐ x ∂sumLaw d a n, 0 ≤ x := by
  have H : ∀ᵐ w ∂iidLaw a, ∀ i, 0 ≤ w i :=
    ae_all_iff.mpr fun i => ae_of_ae_map (measurable_pi_apply i).aemeasurable
      (p := fun y => 0 ≤ y) (by rw [iidLaw,infinitePi_eval]; exact ha)
  rw [sumLaw,ae_map_iff (measurable_inputSum d 0 n).aemeasurable measurableSet_Ici]
  filter_upwards [H] with w hw
  simp only [inputSum,PoissonMoments.input,zero_add]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => hw _) d.coe_nonneg

lemma Close.sums {a b : RealLaw} {d : ℝ≥0} (h : Close a.law b.law ε)
    (hd : 0 < (d:ℝ)) (ha : ∀ᵐ x ∂a.law, 0 ≤ x) (hb : ∀ᵐ x ∂b.law, 0 ≤ x) (n : ℕ) :
    Close (sumLaw d a n) (sumLaw d b n) (n*ε) := by
  induction n with
  | zero =>
    intro K _ f _ _ _
    have z : inputSum d 0 0 = fun _ => 0 := by ext; simp [inputSum,PoissonMoments.input]
    simp [sumLaw,z,Measure.map_const]
  | succ n ih =>
    intro K k f mf a1 b1
    rw [sumLaw_succ,sumLaw_succ,integral_map (by fun_prop) mf.aestronglyMeasurable,
      integral_map (by fun_prop) mf.aestronglyMeasurable,Nat.cast_succ,add_mul,one_mul]
    refine ih.prod h (sumLaw_nn d ha n) (sumLaw_nn d hb n) ha hb k (by fun_prop)
      (fun x i j => a1 _ (add_nonneg i (div_nonneg j hd.le))) ?_
    intro e he x y l r
    exact b1 e he _ _ (l.add ((r.div (Rel.refl le_rfl hd.le) hd hd).mono (by simp)))

lemma Close.input {a b : RealLaw} {d : ℝ≥0} (h : Close a.law b.law ε)
    (hd : 0 < (d:ℝ)) (ha : ∀ᵐ x ∂a.law, 0 ≤ x) (hb : ∀ᵐ x ∂b.law, 0 ≤ x) :
    Close (mixture d 0 a).law (mixture d 0 b).law (d*ε) := by
  intro K k f mf i l
  have u {c : RealLaw} (hc : ∀ᵐ x ∂c.law, 0 ≤ x) :
      HasSum (fun n => poissonWeight d n * ∫ x, f x ∂sumLaw d c n) (∫ x, f x ∂(mixture d 0 c).law) := by
    have j : Integrable f (mixture d 0 c).law := .of_bound mf.aestronglyMeasurable K
      ((input_nn d le_rfl hc).mono fun _ x => i _ x)
    unfold mixture at *
    refine (hasSum_integral_measure j).congr_fun fun n => ?_
    rw [integral_smul_measure,poissonMeasure_singleton_eq,ENNReal.toReal_ofReal poissonWeight_nonneg,
      smul_eq_mul]
    rfl
  rw [← Real.norm_eq_abs]
  refine ((u ha).sub (u hb)).norm_le_of_bounded
    (((PoissonMoments.hasSum_count d).mul_right ε).mul_left K) ?_
  intro n
  rw [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg poissonWeight_nonneg]
  exact (mul_le_mul_of_nonneg_left (h.sums hd ha hb n k f mf i l) poissonWeight_nonneg).trans_eq (by ring)

end SparseLaw.Slope.LogInsert
