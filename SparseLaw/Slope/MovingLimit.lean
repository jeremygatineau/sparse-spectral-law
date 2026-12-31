module

public import SparseLaw.Slope.LocalPower
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Varying the degree, price and positive width

Near a fixed nonzero stationary law the fractional moment bound gives
compactness. The full limit cannot escape this neighbourhood because it
would have to cross a sphere excluding both the stationary and zero laws.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Moving
open PoissonLaw Stationary LogInsert

variable (b : Base)

lemma tight {z : ℕ → Params} (h : ∀ n, z n ∈ domain) {r K : ℝ} (hr : 0 < r)
    (L : ∀ᶠ n in atTop, moment (asLaw (field (z n))) r ≤ K) :
    IsTightMeasureSet (range fun n => (field (z n) : Measure ℝ)) := by
  apply Eigen.tight_range
  intro ε e
  obtain ⟨M,m,l⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_rpow_atTop hr).eventually (eventually_ge_atTop (K/ε)))).exists
  refine ⟨Icc 0 M,isCompact_Icc,?_⟩
  filter_upwards [L] with n j
  let μ := (field (z n) : Measure ℝ)
  have i : Integrable (fun x => x^r) μ := width_integrable (a := asLaw (field (z n)))
    (dp (h n)) (h n).2.1 (h n).2.2 hr (fixed (h n))
  have k : Integrable ((Icc 0 M)ᶜ.indicator (fun _ => M^r)) μ :=
    (integrable_const _).indicator measurableSet_Icc.compl
  have g : ∀ᵐ x ∂μ, (Icc 0 M)ᶜ.indicator (fun _ => M^r) x ≤ x^r := by
    filter_upwards [(fixed (h n)).nonneg] with x hx
    by_cases u : x ≤ M
    · rw [indicator_of_notMem (notMem_compl_iff.mpr (show x ∈ Icc 0 M from ⟨hx,u⟩))]
      exact Real.rpow_nonneg hx _
    rw [indicator_of_mem (show x ∈ (Icc 0 M)ᶜ from fun a => u a.2)]
    exact Real.rpow_le_rpow m.le (le_of_not_ge u) hr.le
  have w := (integral_mono_ae k i g).trans j
  rw [integral_indicator_const _ measurableSet_Icc.compl,smul_eq_mul] at w
  have H := w.trans ((div_le_iff₀ e).mp l)
  exact (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos m r)).mp (by rwa [mul_comm ε])

lemma local_compact :
    ∃ W ∈ 𝓝 (pm b.a), ∀ z : ℕ → Params, (∀ n, z n ∈ domain) →
      Tendsto z atTop (𝓝 (atBase b)) → (∀ n, field (z n) ∈ W) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => field (z (φ n))) atTop (𝓝 (pm b.a)) := by
  obtain ⟨r,hr,g⟩ := small_power b
  obtain ⟨K,_,L⟩ := local_bound b hr g
  have e : pm b.a ≠ diracProba 0 := fun h =>
    b.nz (congrArg (fun μ : ProbabilityMeasure ℝ => (μ : Measure ℝ)) h)
  obtain ⟨W,w,o,p⟩ := exists_mem_nhds_isClosed_subset
    (isClosed_singleton.isOpen_compl.mem_nhds (show pm b.a ∈ ({diracProba 0} : Set LawSpace)ᶜ from e))
  obtain ⟨U,u,V,v,i⟩ := mem_nhds_prod_iff.mp L
  change ∀ ⦃z : Data⦄, z ∈ U ×ˢ V → z.1 ∈ domain →
    Fixed (degree z.1) z.1.2.1 z.1.2.2 (z.2 : Measure ℝ) → moment (asLaw z.2) r ≤ K at i
  refine ⟨V ∩ W,inter_mem v w,?_⟩
  intro z h Z m
  have J : ∀ᶠ n in atTop, moment (asLaw (field (z n))) r ≤ K := by
    filter_upwards [Z.eventually u] with n j
    exact @i (z n,field (z n)) ⟨j,(m n).1⟩ (h n) (fixed (h n))
  have T := tight h hr.1 J
  obtain ⟨μ, -, φ,hφ,Q⟩ := (isCompact_closure_of_isTightMeasureSet (S := range (field ∘ z))
    (T.subset (by rintro _ ⟨_,⟨j,rfl⟩,rfl⟩; exact ⟨j,rfl⟩))).tendsto_subseq
      fun j => subset_closure (mem_range_self j)
  have nz : (μ : Measure ℝ) ≠ Measure.dirac 0 := by
    have l : μ ∈ W := o.mem_of_tendsto Q (.of_forall fun n => (m _).2)
    exact fun e => (p l) (Subtype.ext e)
  have D := degree_limit (Z.comp hφ.tendsto_atTop)
  rw [degree_at] at D
  have F : Fixed b.d b.q 0 (μ : Measure ℝ) :=
    closed_fixed (m := fun n => asLaw (field (z (φ n)))) (a := asLaw μ) b.dp b.hq D
      (Z.snd_nhds.fst_nhds.comp hφ.tendsto_atTop)
      (Z.snd_nhds.snd_nhds.comp hφ.tendsto_atTop)
      (fun n => (show 0 < (z (φ n)).2.2 from (h _).2.2).le) (fun n => fixed (h _)) Q
  have eq : μ = pm b.a := Subtype.ext (Joint.unique (a := asLaw μ) (c := b.a)
    b.hd b.hq ⟨F,nz⟩ ⟨b.law,b.nz⟩)
  rw [eq] at Q
  exact ⟨φ,hφ,Q⟩

variable {d : ℝ≥0} (hd : 1 < (d:ℝ)) (x : Price)

lemma vertical :
    Tendsto (fun n : ℕ => field ((d:ℝ),(x:ℝ),1/((n:ℝ)+1))) atTop (𝓝 (pm (law hd x))) := by
  refine ((spec hd x).2.comp (approach x)).congr fun n => ?_
  have i : ((d:ℝ),(x:ℝ),1/((n:ℝ)+1)) ∈ domain :=
    ⟨hd,x.2.1,show 0 < 1/((n:ℝ)+1) by positivity⟩
  simp only [Function.comp_apply,field,dite_eq_left i,degree,Real.toNNReal_coe]

theorem joint_limit : Tendsto field (𝓝[domain] (atBase (base hd x))) (𝓝 (pm (law hd x))) := by
  let _ := TopologicalSpace.metrizableSpaceMetric LawSpace
  let b := base hd x
  let z (n : ℕ) : Params := ((d:ℝ),(x:ℝ),1/((n:ℝ)+1))
  have h n : z n ∈ domain := ⟨hd,x.2.1,show 0 < 1/((n:ℝ)+1) by positivity⟩
  have Z : Tendsto z atTop (𝓝 (atBase b)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨W,w,A⟩ := local_compact b
  obtain ⟨r,p,R⟩ := Metric.mem_nhds_iff.mp w
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  by_contra! bad
  let t := min (r/2) ε
  have tp : 0 < t := lt_min (half_pos p) e
  let S := {y | dist (field y) (pm b.a) = t ∧ y ∈ domain}
  have m : atBase b ∈ closure S := by
    refine Metric.mem_closure_iff.mpr fun δ l => ?_
    obtain ⟨n,i,j⟩ := ((Z.eventually (Metric.ball_mem_nhds _ l)).and
      (Metric.tendsto_nhds.mp (vertical hd x) _ tp)).exists
    obtain ⟨y,⟨k,c⟩,g⟩ := (((frequently_nhdsWithin_iff.mp bad).and_eventually
      (Metric.ball_mem_nhds _ l))).exists
    have conn : IsPreconnected (Metric.ball (atBase b) δ ∩ domain) :=
      ((convex_ball _ _).inter ((convex_Ioi (1:ℝ)).prod
        ((convex_Ioi (0:ℝ)).prod (convex_Ioi (0:ℝ))))).isPreconnected
    have f : ContinuousOn (fun v => dist (field v) (pm b.a)) (Metric.ball (atBase b) δ ∩ domain) :=
      continuous_dist.comp_continuousOn ((continuous.mono inter_subset_right).prodMk continuousOn_const)
    obtain ⟨v,⟨i',j'⟩,e'⟩ := conn.intermediate_value
      (show z n ∈ Metric.ball (atBase b) δ ∩ domain from ⟨i,h _⟩)
      (show y ∈ Metric.ball (atBase b) δ ∩ domain from ⟨g,c⟩) f
      (show t ∈ Icc _ _ from ⟨j.le,(min_le_right _ _).trans k⟩)
    exact ⟨v,⟨e',j'⟩,by rw [dist_comm]; exact i'⟩
  obtain ⟨y,H,L⟩ := mem_closure_iff_seq_limit.mp m
  obtain ⟨φ,_,M⟩ := A y (fun n => (H n).2) L (fun n =>
    R (show field (y n) ∈ Metric.ball (pm b.a) r from
      (H n).1.trans_lt ((min_le_left _ _).trans_lt (half_lt_self p))))
  obtain ⟨n,i⟩ := (Metric.tendsto_nhds.mp M _ tp).exists
  exact i.ne (H _).1

end SparseLaw.Slope.Survival.Moving
