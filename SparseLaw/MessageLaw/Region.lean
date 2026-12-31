module

public import SparseLaw.MessageLaw.Rounded
public import SparseLaw.MessageLaw.Large
public import SparseLaw.MessageLaw.Approx
public import SparseLaw.MessageLaw.Smooth
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Uniform tail bounds in a neighborhood of the rounded list law -/

open MeasureTheory Filter Topology Set
open scoped NNReal
noncomputable section
namespace SparseLaw.MessageLaw
open Stationary Stationary.Tree

variable {d : ℝ≥0} {l u : ℝ}

private def clip (a x : ℝ) := min (max x 0) a

private lemma clip_lip (a x y : ℝ) : |clip a x - clip a y| ≤ |x-y| := by
  simpa [Real.dist_eq, clip] using
    ((LipschitzWith.id.max_const (0:ℝ)).min_const a).dist_le_mul x y

private lemma region_test (hd : 1 < (d:ℝ)) (hl : 1/(d:ℝ) < l) (hu : 0 < u)
    {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ) (mf : Measurable f)
    (hf : ∀ x, |f x| ≤ 1) (lip : ∀ x y, |f x - f y| ≤ |x-y|) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ᶠ v in 𝓝[>] (0:ℝ), ∀ n : ℕ, n₀ ≤ n →
      ∀ q ∈ Icc l u, ∀ R : Rounded d q v n, ∀ L : ListParams n,
      L.d = (d:ℝ) → L.v = v → ∀ S : FiniteLaw, disc (base L R.P) S ≤ δ →
      Measurable (inputs d q v).V ∧
      Integrable (fun w => f ((inputs d q v).V w)) (poisson d) ∧
      |S.E f - ∫ w, f ((inputs d q v).V w) ∂poisson d| ≤ ε := by
  obtain ⟨M,hM,mom⟩ := uniform_moment hd hl hu 2
  obtain ⟨C,_,approx⟩ := stationary_list_error hd hM
  obtain ⟨δ,hδ,test⟩ := bounded_lipschitz_test zero_lt_one zero_lt_one (half_pos hε)
  obtain ⟨N,hN⟩ := exists_nat_gt (max (2*(d:ℝ)) (C/(ε/2)))
  refine ⟨δ,hδ,N,?_⟩
  filter_upwards [mom,self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))] with v hm (hv : 0 < v) hv' n hn q hq R L ld lv S hs
  have ⟨nd,ne⟩ := max_lt_iff.mp (hN.trans_le (Nat.cast_le.mpr hn))
  have dp := zero_lt_one.trans hd
  have qp := ((one_div_pos.mpr dp).trans hl).trans_le hq.1
  have mv : Measurable (inputs d q v).V :=
    measurable_branchInput d v (stationary_spec dp qp hv).1 true
  refine ⟨mv,.of_bound (mf.comp mv).aestronglyMeasurable 1
    (Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hf ((inputs d q v).V w)),?_⟩
  have a := approx n nd.le q v qp hv hv'.le (hm q hq) L ld lv R.P R.r R.meas R.finite
    R.nn R.error R.eval f mf (fun x _ => (hf x).trans (le_add_of_nonneg_right (sq_nonneg x)))
    (fun x y hx hy => (lip x y).trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith)))
  have b := test (base L R.P) S hs f (fun x _ => hf x)
    (fun x y _ _ => by simpa using lip x y)
  have np : (0:ℝ) < n := by linarith
  have err : C/n ≤ ε/2 := (div_le_iff₀ np).mpr (by
    rw [mul_comm]; exact ((div_lt_iff₀ (half_pos hε)).mp ne).le)
  unfold base at b
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp (a.trans err)).1, (abs_le.mp (a.trans err)).2,
    (abs_le.mp b).1, (abs_le.mp b).2]

private lemma clip_bound {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (x : ℝ) :
    |clip a x| ≤ 1 := by
  rw [abs_of_nonneg (show 0 ≤ clip a x from le_min (le_max_right _ _) ha)]
  exact (min_le_right _ _).trans ha'

/-- The small-input probability stays strictly below the branching threshold. -/
theorem region_small (hd : 1 < (d:ℝ)) (hl : 1/(d:ℝ) < l) (hu : 0 < u) (hu' : u < 1) :
    ∃ c e δ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ e ∧ e < 1/(d:ℝ) ∧ 0 < δ ∧
      ∃ n₀ : ℕ, ∀ᶠ v in 𝓝[>] (0:ℝ), ∀ n : ℕ, n₀ ≤ n →
      ∀ q ∈ Icc l u, ∀ R : Rounded d q v n, ∀ L : ListParams n,
      L.d = (d:ℝ) → L.v = v → ∀ S : FiniteLaw, disc (base L R.P) S ≤ δ →
      S.E (fun x => Loss.ind (x ≤ c)) ≤ e := by
  obtain ⟨t,b,ht,hb,gap,tail⟩ := input_small hd hl hu hu'
  obtain ⟨e,be,ed⟩ := exists_between gap
  let c := min (t/2) 1
  have hc : 0 < c := lt_min (half_pos ht) zero_lt_one
  have hc' : c ≤ 1 := min_le_right _ _
  have ct : c ≤ t/2 := min_le_left _ _
  let f := fun x => clip c (t-x)
  obtain ⟨δ,hδ,N,test⟩ := region_test hd hl hu (mul_pos hc (sub_pos.mpr be)) f
    (by unfold f clip; fun_prop) (fun _ => clip_bound hc.le hc' _)
    (fun x y => by
      unfold f
      refine (clip_lip _ _ _).trans ?_
      rw [sub_sub_sub_cancel_left, abs_sub_comm])
  refine ⟨c,e,δ,hc,hc',hb.trans be.le,ed,hδ,N,?_⟩
  filter_upwards [tail,test] with v h htst n hn q hq R L ld lv S hs
  obtain ⟨mv,i,err⟩ := htst n hn q hq R L ld lv S hs
  let A := {w | (inputs d q v).V w ≤ t}
  have ma : MeasurableSet A := mv measurableSet_Iic
  have upper := integral_mono i (((integrable_const (1:ℝ)).indicator ma).const_mul c)
    (fun w => by
      change f _ ≤ c * A.indicator (fun _ => (1:ℝ)) w
      by_cases hw : w ∈ A
      · rw [indicator_of_mem hw, mul_one]
        exact min_le_right _ _
      rw [indicator_of_notMem hw, mul_zero]
      have hw' : ¬ (inputs d q v).V w ≤ t := hw
      exact (min_le_left _ _).trans (max_le (sub_nonpos.mpr (not_le.mp hw').le) le_rfl))
  rw [integral_const_mul] at upper
  have mass : (∫ w, A.indicator (fun _ => (1:ℝ)) w ∂poisson d) = (poisson d).real A :=
    integral_indicator_one ma
  rw [mass] at upper
  have lower : S.E (fun x => c * Loss.ind (x ≤ c)) ≤ S.E f := by
    apply S.mono
    intro x _
    by_cases hx : x ≤ c
    · rw [Loss.ind_true hx, mul_one]
      exact le_min (le_max_of_le_left (by linarith)) le_rfl
    rw [Loss.ind_false hx, mul_zero]
    exact le_min (le_max_right _ _) hc.le
  rw [S.mul] at lower
  apply le_of_mul_le_mul_left _ hc
  linarith only [lower, (abs_le.mp err).2, upper.trans (mul_le_mul_of_nonneg_left (h q hq) hc.le)]

/-- Any fixed upper tail retains a positive amount of mass. -/
theorem region_large (hd : 1 < (d:ℝ)) (hl : 1/(d:ℝ) < l) (hu : 0 < u) (hu' : u < 1)
    (H : ℝ) : ∃ m δ : ℝ, 0 < m ∧ 0 < δ ∧
      ∃ n₀ : ℕ, ∀ᶠ v in 𝓝[>] (0:ℝ), ∀ n : ℕ, n₀ ≤ n →
      ∀ q ∈ Icc l u, ∀ R : Rounded d q v n, ∀ L : ListParams n,
      L.d = (d:ℝ) → L.v = v → ∀ S : FiniteLaw, disc (base L R.P) S ≤ δ →
      Large H m S := by
  obtain ⟨b,hb,tail⟩ := input_large hd hl hu hu' (H+1)
  let f := fun x => clip 1 (x-H)
  obtain ⟨δ,hδ,N,test⟩ := region_test hd hl hu (half_pos hb) f
    (by unfold f clip; fun_prop) (fun _ => clip_bound zero_le_one le_rfl _)
    (fun x y => by
      unfold f
      refine (clip_lip _ _ _).trans ?_
      rw [sub_sub_sub_cancel_right])
  refine ⟨b/2,δ,half_pos hb,hδ,N,?_⟩
  filter_upwards [tail,test] with v h htst n hn q hq R L ld lv S hs
  obtain ⟨mv,i,err⟩ := htst n hn q hq R L ld lv S hs
  let A := {w | H+1 ≤ (inputs d q v).V w}
  have ma : MeasurableSet A := mv measurableSet_Ici
  have lower := integral_mono ((integrable_const (1:ℝ)).indicator ma) i (fun w => by
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw]
      have hw' : H+1 ≤ (inputs d q v).V w := hw
      exact le_min (le_max_of_le_left (by linarith)) le_rfl
    rw [indicator_of_notMem hw]
    exact le_min (le_max_right _ _) zero_le_one)
  have mass : (∫ w, A.indicator (fun _ => (1:ℝ)) w ∂poisson d) = (poisson d).real A :=
    integral_indicator_one ma
  rw [mass] at lower
  have upper : S.E f ≤ S.E (fun x => Loss.ind (H ≤ x)) := by
    apply S.mono
    intro x _
    by_cases hx : H ≤ x
    · rw [Loss.ind_true hx]
      exact min_le_right _ _
    rw [Loss.ind_false hx]
    exact (min_le_left _ _).trans (max_le (sub_nonpos.mpr (not_le.mp hx).le) le_rfl)
  unfold Large
  linarith only [upper, (abs_le.mp err).1, (h q hq).trans lower]

end SparseLaw.MessageLaw
