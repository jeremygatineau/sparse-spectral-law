module

public import SparseLaw.Tree.Realization
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Amplifying a positive stationary tail by Poisson branching -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal
noncomputable section
namespace SparseLaw.MessageLaw
open Stationary Stationary.Tree PoissonMoments

variable {d : ℝ≥0} {l u q η c p : ℝ}

private lemma real_mono {s t : Set Env} (h : s ≤ᵐ[poisson d] t) :
    (poisson d).real s ≤ (poisson d).real t :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

private lemma generating (d : ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n => poissonWeight d n * x^n) (Real.exp (d*(x-1))) := by
  let r : ℝ≥0 := ⟨d*x, by positivity⟩
  have H := (hasSum_poissonWeight r).mul_left (Real.exp (d*(x-1)))
  rw [mul_one] at H
  refine H.congr_fun fun n => ?_
  simp only [poissonWeight, show (r:ℝ) = d*x from rfl, mul_pow]
  rw [← mul_div_assoc, ← mul_assoc, ← Real.exp_add, show (d:ℝ)*(x-1) + -(d*x) = -d by ring]
  ring

/-- One child above c suffices for either input to exceed c/d. -/
lemma small_inputs (hd : 0 < (d:ℝ)) (hq : 0 < q) (he : 0 < η)
    (hp : p ≤ (poisson d).real {w | c < stationary d q η w}) :
    (poisson d).real {w | (inputs d q η).U w ≤ c/d} ≤ Real.exp (-(d*p)) ∧
    (poisson d).real {w | (inputs d q η).V w ≤ c/d} ≤ Real.exp (-(d*p)) := by
  let x := stationary d q η
  obtain ⟨mx,F,_⟩ := stationary_spec hd hq he
  have S := (root_step d η mx).2
  have nn : ∀ᵐ w ∂poisson d, 0 ≤ x w := ae_of_ae_map mx.aemeasurable F.nonneg
  have mv : Measurable (inputs d q η).V := measurable_branchInput d η mx true
  have z : MeasurableSet (Iic (c/(d:ℝ))) := measurableSet_Iic
  have int {Y : Env → ℝ} (mY : Measurable Y) :
      (∫ w, (Iic (c/(d:ℝ))).indicator 1 (Y w) ∂poisson d) =
      (poisson d).real {w | Y w ≤ c/d} := integral_indicator_one (mY z)
  have H := S.mix.hasSum_integral mv.aemeasurable
    (fun i => (S.measurable i).aemeasurable) (measurable_one.indicator z)
    ((integrable_const 1).indicator (mv z))
  change HasSum _ (∫ w, (Iic (c/(d:ℝ))).indicator 1 ((inputs d q η).V w) ∂poisson d) at H
  rw [int mv] at H
  suffices hv : (poisson d).real {w | (inputs d q η).V w ≤ c/d} ≤ Real.exp (-(d*p)) from
    ⟨le_trans (le_of_eq (congrArg ENNReal.toReal (S.copies.measure_mem_eq z))) hv, hv⟩
  refine le_trans (hasSum_le ?_ H (generating d
    (measureReal_nonneg (μ := poisson d) (s := {w | x w ≤ c})))) ?_
  · intro n
    refine mul_le_mul_of_nonneg_left ?_ poissonWeight_nonneg
    have mi : Measurable (input (childMessage x) η d n) :=
      measurable_const.add ((Finset.measurable_fun_sum (Finset.range n)
        fun i _ => S.measurable i).div_const (d:ℝ))
    have sub : {w | input (childMessage x) η d n w ≤ c/d} ≤ᵐ[poisson d]
        ⋂ i ∈ Finset.range n, childMessage x i ⁻¹' Iic c := by
      filter_upwards [ae_all_iff.mpr (S.child_nonneg nn)] with w hw h
      refine mem_iInter₂.mpr fun i hi => ?_
      change η + (∑ j ∈ Finset.range n, childMessage x j w) / d ≤ c/d at h
      exact (Finset.single_le_sum (f := fun j => childMessage x j w) (fun j _ => hw j) hi).trans
        ((div_le_div_iff_of_pos_right hd).mp (by linarith))
    have a (i) : poisson d (childMessage x i ⁻¹' Iic c) = poisson d {w | x w ≤ c} :=
      (S.children i).measure_mem_eq measurableSet_Iic
    rw [int mi]
    refine (real_mono sub).trans ?_
    rw [measureReal_def, S.iid.measure_inter_preimage_eq_mul (Finset.range n)
      (sets := fun _ => Iic c) fun _ _ => measurableSet_Iic]
    dsimp [x] at a ⊢
    simp [a, measureReal_def]
  · rw [show {w | x w ≤ c} = {w | c < x w}ᶜ by ext; simp,
      probReal_compl_eq_one_sub (measurableSet_lt measurable_const mx)]
    exact Real.exp_le_exp.mpr (by nlinarith)

private def Attains (d : ℝ≥0) (l u p : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ q ∈ Icc l u,
    p ≤ (poisson d).real {w | c < stationary d q η w}

/-- The mean bound makes the loss from large U arbitrarily small. -/
private lemma improve (hd : 0 < (d:ℝ)) (hl : 0 < l) (hu : 0 < u) (hu' : u < 1)
    (bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ q ∈ Icc l u,
      (∫ w, (stationary d q η w)^1 ∂poisson d) ≤ C)
    (hp : Attains d l u p) {r : ℝ} (hr : r < 1 - Real.exp (-(d*p))) :
    Attains d l u r := by
  obtain ⟨C,hC,hb⟩ := bound
  obtain ⟨c,hc,ht⟩ := hp
  let ε := 1 - Real.exp (-(d*p)) - r
  have hε : 0 < ε := sub_pos.mpr hr
  let B := (C+1)/ε
  have hB : 0 < B := by unfold B; positivity
  let a := c/(d:ℝ)
  have ha : 0 < a := div_pos hc hd
  let t := a/(u+B*a)
  refine ⟨t, div_pos ha (by positivity), ?_⟩
  filter_upwards [hb, ht, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds hu)] with η hCη hcη he he1 q hq
  change 0 < η at he
  change η < u at he1
  have hq0 := hl.trans_le hq.1
  let P := inputs d q η
  have L := inputs_law hd hq0 he
  have eq := stationary_eq hd hq0 he
  have huB : (poisson d).real {w | B ≤ P.U w} ≤ ε := by
    have m := (L.moments hd hq0 he).one
    have mk := mul_meas_ge_le_integral_of_nonneg ((L.positive he).mono fun _ h => h.1.le)
      (L.copies.integrable_iff.mpr m.int) B
    rw [L.copies.integral_eq, m.eq, ← integral_congr_ae eq] at mk
    have h := hCη q hq
    simp only [pow_one] at h
    apply le_of_mul_le_mul_left _ hB
    rw [show B * ε = C+1 from div_mul_cancel₀ _ hε.ne']
    exact mk.trans (add_le_add h (he1.trans hu').le)
  have hv := (small_inputs hd hq0 he (hcη q hq)).2
  have sub : {w | t < stationary d q η w}ᶜ ≤ᵐ[poisson d]
      {w | B ≤ P.U w} ∪ {w | P.V w ≤ a} := by
    filter_upwards [eq, L.positive he] with w ew pos h
    by_contra bad
    have ub : P.U w < B := lt_of_not_ge fun h => bad (.inl h)
    have va : a < P.V w := lt_of_not_ge fun h => bad (.inr h)
    apply h
    change t < stationary d q η w
    rw [ew]
    change a/(u+B*a) < P.V w / (q + P.U w * P.V w)
    rw [div_lt_div_iff₀ (by positivity) (by have := pos.1; have := pos.2; positivity)]
    nlinarith [mul_lt_mul_of_pos_right va hu, mul_le_mul_of_nonneg_left hq.2 ha.le,
      mul_lt_mul_of_pos_right ub (mul_pos ha pos.2)]
  have h := (real_mono sub).trans ((measureReal_union_le _ _).trans (add_le_add huB hv))
  rw [probReal_compl_eq_one_sub (measurableSet_lt measurable_const
    (stationary_spec hd hq0 he).1)] at h
  unfold ε at h
  linarith

/-- At the supremum s of attainable probabilities, 1 - exp(-ds) ≤ s.
If exp(ds) ≤ d then exp(ds) - 1 ≤ ds, contradicting strict convexity. -/
private lemma amplify_prob (hd : 0 < (d:ℝ)) {S : Set ℝ} (hp : p ∈ S) (hp0 : 0 < p)
    (step : ∀ x ∈ S, ∀ y < 1 - Real.exp (-(d*x)), y ∈ S) :
    ∃ x ∈ S, Real.exp (-(d*x)) < 1/(d:ℝ) := by
  by_contra! fail
  have le (x) (hx : x ∈ S) : Real.exp (d*x) ≤ d := by
    have h := fail x hx
    rw [Real.exp_neg, ← one_div] at h
    exact le_of_not_gt fun he => (one_div_lt_one_div_of_lt hd he).not_ge h
  have b : BddAbove S := by
    refine ⟨1, fun x hx => le_of_mul_le_mul_left ?_ hd⟩
    linarith [Real.add_one_le_exp (d*x), le x hx]
  have ne : S.Nonempty := ⟨p,hp⟩
  let s := sSup S
  have hs : s ∈ closure S := (isLUB_csSup ne b).mem_closure ne
  have sp : 0 < s := hp0.trans_le (le_csSup b hp)
  have ed : Real.exp (d*s) ≤ d :=
    closure_minimal (t := {x : ℝ | Real.exp (d*x) ≤ d}) (fun x hx => le x hx)
      (isClosed_le (by fun_prop) continuous_const) hs
  have gain : 1 - Real.exp (-(d*s)) ≤ s := by
    refine closure_minimal (t := {x : ℝ | 1 - Real.exp (-(d*x)) ≤ s}) ?_
      (isClosed_le (by fun_prop) continuous_const) hs
    intro x hx
    exact le_of_forall_lt_imp_le_of_dense fun y hy => le_csSup b (step x hx y hy)
  rw [Real.exp_neg, ← one_div] at gain
  have g := (le_div_iff₀ (Real.exp_pos (d*s))).mp (show 1-s ≤ 1/Real.exp (d*s) by linarith)
  nlinarith [Real.add_one_lt_exp (mul_pos hd sp).ne', mul_le_mul_of_nonneg_right ed sp.le]

/-- A uniform positive tail and a bounded first moment force the small-input
probability strictly below the reciprocal branching factor. -/
theorem amplify (hd : 1 < (d:ℝ)) (hl : 1/(d:ℝ) < l) (hu : 0 < u) (hu' : u < 1)
    (big : ∃ c : ℝ, 0 < c ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ q ∈ Set.Icc l u,
      c ≤ (poisson d).real {w | c < stationary d q η w})
    (bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ q ∈ Set.Icc l u,
      (∫ w, (stationary d q η w)^1 ∂poisson d) ≤ C) :
    ∃ c e : ℝ, 0 < c ∧ 0 ≤ e ∧ e < 1/(d:ℝ) ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ q ∈ Set.Icc l u,
      (poisson d).real {w | (inputs d q η).U w ≤ c} ≤ e := by
  have dp := zero_lt_one.trans hd
  have lp := (one_div_pos.mpr dp).trans hl
  obtain ⟨p,hp,ht⟩ := big
  obtain ⟨x,⟨c,hc,tail⟩,gap⟩ := amplify_prob dp (S := {x | Attains d l u x})
    (p := p) ⟨p,hp,ht⟩ hp (fun _ hx _ hy => improve dp lp hu hu' bound hx hy)
  refine ⟨c/d, _, div_pos hc dp, (Real.exp_pos _).le, gap, ?_⟩
  filter_upwards [tail, self_mem_nhdsWithin] with η hη he q hq
  exact (small_inputs dp (lp.trans_le hq.1) he (hη q hq)).1

end SparseLaw.MessageLaw
