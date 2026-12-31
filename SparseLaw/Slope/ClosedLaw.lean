module

public import SparseLaw.Slope.ConditionalLaw
public import SparseLaw.Tree.Realization
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section


/-! # Passing the stationary equation to the limit

The Poisson input transform passes to weak limits, including varying
degrees. The denominator can be extended continuously off the positive
orthant because the limiting price is strictly positive.
-/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Stationary

def pm (a : RealLaw) : ProbabilityMeasure ℝ := ⟨a.law,a.prob⟩

variable {d : ℝ≥0} {q : ℝ} {a : RealLaw} {ds : ℕ → ℝ≥0} {v p : ℕ → ℝ} {m : ℕ → RealLaw}

private lemma scale_limit (hd : 0 < (d:ℝ)) (D : Tendsto (fun n => (ds n:ℝ)) atTop (𝓝 d))
    (M : Tendsto (fun n => pm (m n)) atTop (𝓝 (pm a))) (t : ℝ) :
    Tendsto (fun n => charFun (m n).law (t/ds n)) atTop (𝓝 (charFun a.law (t/d))) := by
  let g := fun z : ℝ × ℝ => (max ((d:ℝ)/2) z.1)⁻¹ * z.2
  have c : Continuous g := by
    unfold g
    exact (continuous_const.max continuous_fst).inv₀
      (fun z => ((half_pos hd).trans_le (le_max_left _ _)).ne') |>.mul continuous_snd
  have e (x : ℝ) (hx : (d:ℝ)/2 ≤ x) (b : RealLaw) :
      charFun (((diracProba x).prod (pm b)).map g : Measure ℝ) t = charFun b.law (t/x) := by
    change charFun (((Measure.dirac x).prod b.law).map g) t = _
    rw [Measure.dirac_prod,Measure.map_map c.measurable (by fun_prop)]
    simp only [g,Function.comp_def,max_eq_right hx,charFun_map_mul]
    rw [div_eq_inv_mul]
  have A := (ProbabilityMeasure.continuous_prod.tendsto _).comp
    (((continuous_diracProba.tendsto _).comp D).prodMk_nhds M)
  have B := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ A c
  rw [← e d (half_lt_self hd).le a]
  refine (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp B t).congr' ?_
  filter_upwards [D.eventually (lt_mem_nhds (half_lt_self hd))] with n hn using e _ hn.le _

theorem input_limit {η : ℝ} (hd : 0 < (d:ℝ)) (D : Tendsto (fun n => (ds n:ℝ)) atTop (𝓝 d))
    (V : Tendsto v atTop (𝓝 η)) (M : Tendsto (fun n => pm (m n)) atTop (𝓝 (pm a))) :
    Tendsto (fun n => pm (mixture (ds n) (v n) (m n))) atTop (𝓝 (pm (mixture d η a))) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  change Tendsto (fun n => charFun (compound (ds n) (ds n) (v n) (m n)).law t) _
    (𝓝 (charFun (compound d d η a).law t))
  simp only [compound_wave]
  exact (Complex.continuous_exp.continuousAt.tendsto.comp
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp D).mul
      ((scale_limit hd D M t).sub_const 1))).mul
    (Complex.continuous_exp.continuousAt.tendsto.comp
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp (V.const_mul t)).mul_const Complex.I))

lemma keep_closed {K : Set ℝ} (c : IsClosed K)
    (M : Tendsto (fun n => pm (m n)) atTop (𝓝 (pm a))) {b : ℝ≥0∞}
    (h : ∀ᶠ n in atTop, b ≤ (m n).law K) : b ≤ a.law K :=
  (le_limsup_of_frequently_le h.frequently).trans
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto M c)

lemma closed_nn (M : Tendsto (fun n => pm (m n)) atTop (𝓝 (pm a)))
    (N : ∀ n, ∀ᵐ x ∂(m n).law, 0 ≤ x) : ∀ᵐ x ∂a.law, 0 ≤ x := by
  have h : 1 ≤ a.law (Ici 0) := keep_closed isClosed_Ici M (.of_forall fun n =>
    ((prob_compl_eq_zero_iff measurableSet_Ici).mp (ae_iff.mp (N n))).ge)
  exact ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Ici).mpr (le_antisymm prob_le_one h))

private def pair (b : RealLaw) := (pm b).prod (pm b)

private lemma pair_nn {b : RealLaw} (H : ∀ᵐ x ∂b.law, 0 ≤ x) :
    ∀ᵐ z ∂b.law.prod b.law, 0 ≤ z.1*z.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae H,
    Measure.quasiMeasurePreserving_snd.ae H] with z h i using mul_nonneg h i

/-- Any probability limit at a positive price solves the zero-width equation. -/
theorem closed_fixed {η : ℝ} (hd : 0 < (d:ℝ)) (hq : 0 < q)
    (D : Tendsto (fun n => (ds n:ℝ)) atTop (𝓝 d)) (P : Tendsto p atTop (𝓝 q))
    (V : Tendsto v atTop (𝓝 η)) (hv : ∀ n, 0 ≤ v n)
    (F : ∀ n, Fixed (ds n) (p n) (v n) (m n).law)
    (M : Tendsto (fun n => pm (m n)) atTop (𝓝 (pm a))) : Fixed d q η a.law := by
  have ha := closed_nn M fun n => (F n).nonneg
  have L := input_limit hd D V M
  let g (z : ℝ × ℝ × ℝ) := z.2.2 / (max (q/2) z.1 + max 0 (z.2.1*z.2.2))
  have c : Continuous g := by
    unfold g
    refine Continuous.div (f := fun z : ℝ × ℝ × ℝ => z.2.2) (g := fun z => max (q/2) z.1 + max 0 (z.2.1*z.2.2)) (by fun_prop) (by fun_prop) fun z => ?_
    exact (add_pos_of_pos_of_nonneg ((half_pos hq).trans_le (le_max_left _ _))
      (le_max_left _ _)).ne'
  have eq (x : ℝ) (hx : q/2 ≤ x) (b : RealLaw) (n : ∀ᵐ y ∂b.law, 0 ≤ y) :
      (((diracProba x).prod (pair b)).map g : Measure ℝ) =
        (b.law.prod b.law).map (message x) := by
    change ((Measure.dirac x).prod (b.law.prod b.law)).map g = _
    rw [Measure.dirac_prod, Measure.map_map c.measurable (by fun_prop)]
    apply Measure.map_congr
    filter_upwards [pair_nn n] with y hy using by simp [g,message,max_eq_right hx,max_eq_right hy]
  have A := (ProbabilityMeasure.continuous_prod.tendsto _).comp (L.prodMk_nhds L)
  have B := (ProbabilityMeasure.continuous_prod.tendsto _).comp
    (((continuous_diracProba.tendsto _).comp P).prodMk_nhds A)
  have T := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ B c
  have Z : Tendsto (fun n => pm (m n)) atTop
      (𝓝 (((diracProba q).prod (pair (mixture d η a))).map g)) := by
    refine T.congr' ?_
    filter_upwards [P.eventually (lt_mem_nhds (half_lt_self hq))] with n hn
    exact Subtype.ext ((eq (p n) hn.le _ (input_nn (ds n) (hv n) (F n).nonneg)).trans (F n).equation)
  refine ⟨a.prob,ha,?_⟩
  exact (eq q (half_lt_self hq).le _ (input_nn d (ge_of_tendsto' V hv) ha)).symm.trans
    (congrArg (fun μ : ProbabilityMeasure ℝ => (μ : Measure ℝ)) (tendsto_nhds_unique Z M))

lemma mass_limit (hq : 0 < q) (M : Tendsto (fun n => pm (m n)) atTop (𝓝 (pm a)))
    (N : ∀ n, ∀ᵐ x ∂(m n).law, 0 ≤ x) :
    Tendsto (fun n => radial q (m n)) atTop (𝓝 (radial q a)) := by
  let g (z : ℝ × ℝ) := max 0 (z.1*z.2)
  let f (z : ℝ × ℝ) := g z / (q+g z)
  have p (z) : 0 ≤ g z := le_max_left _ _
  have c : Continuous g := by unfold g; fun_prop
  have b (z) : f z ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (p z) (add_pos_of_pos_of_nonneg hq (p z)).le,
      (div_le_one (add_pos_of_pos_of_nonneg hq (p z))).mpr (by linarith)⟩
  let F : (ℝ × ℝ) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨f,c.div (continuous_const.add c) (fun z => (add_pos_of_pos_of_nonneg hq (p z)).ne')⟩
    1 (by
      intro x y
      change dist (f x) (f y) ≤ 1
      rw [Real.dist_eq,abs_le]
      obtain ⟨i,j⟩ := b x
      obtain ⟨u,v⟩ := b y
      constructor <;> linarith)
  have e (b : RealLaw) (n : ∀ᵐ x ∂b.law, 0 ≤ x) :
      (∫ z, F z ∂(pair b : Measure (ℝ × ℝ))) = radial q b := by
    apply integral_congr_ae
    filter_upwards [pair_nn n] with z hz
    change f z = mass q z
    simp [f,g,mass,max_eq_right hz]
  have T := (ProbabilityMeasure.continuous_prod.tendsto _).comp (M.prodMk_nhds M)
  rw [← e a (closed_nn M N)]
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp T F).congr fun n => e _ (N n)

lemma regularized_eq (hd : 0 < (d:ℝ)) (hq : 0 < q) {η : ℝ} (he : 0 < η)
    (F : Fixed d q η a.law) :
    1-regularized d q η = radial q (mixture d η a) := by
  have ex : ∃ ν, Fixed d q η ν := ⟨_,F⟩
  have eq {a b : RealLaw} (h : a.law = b.law) : a = b := by cases a; cases b; simp_all only
  have E : (⟨ex.choose,ex.choose_spec.prob⟩ : RealLaw) = a := eq (Fixed.unique hd hq he ex.choose_spec F)
  rw [regularized,dite_eq_left ex,sub_sub_cancel,E]
  rfl

theorem stationary_mass (hd : 0 < (d:ℝ)) (hq : 0 < q)
    (V : Tendsto v atTop (𝓝 0)) (hv : ∀ n, 0 < v n)
    (F : ∀ n, Fixed d q (v n) (m n).law)
    (M : Tendsto (fun n => pm (m n)) atTop (𝓝 (pm a))) :
    Tendsto (fun n => 1-regularized d q (v n)) atTop (𝓝 (radial q (mixture d 0 a))) := by
  have L := input_limit hd (ds := fun _ => d) tendsto_const_nhds V M
  exact (mass_limit hq L (fun n => input_nn d (hv n).le (F n).nonneg)).congr
    fun n => (regularized_eq hd hq (hv n) (F n)).symm

end SparseLaw.Slope.Survival
