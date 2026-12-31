module

public import SparseLaw.Slope.ConditionalJetDirect
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! # Mean-one realization at zero width on the surviving labels -/
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet.Parameters
open Stationary.Tree AmplitudeEdge

variable (P : Parameters)
abbrev env := envMeasure P.law
abbrev Hilbert := Lp ℝ 2 P.env
def oneMean : Set P.Hilbert := {Z | (∫ w, Z w ∂P.env) = 1}

lemma closed : IsClosed P.oneMean := by
  have l : LipschitzWith 1 (fun Z : P.Hilbert => ∫ w, Z w ∂P.env) := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun X Y => ?_
    rw [NNReal.coe_one,one_mul,Real.dist_eq,
      ← integral_sub ((Lp.memLp X).integrable (by norm_num)) ((Lp.memLp Y).integrable (by norm_num)),
      Lp.dist_def,toReal_eLpNorm]
    have m : MemLp (fun w => X w - Y w) (2:ℕ) P.env := by
      simpa using! (Lp.memLp X).sub (Lp.memLp Y)
    simpa using! abs_moment_le m (by omega : 1 ≤ 2)
  exact isClosed_eq l.continuous continuous_const

lemma initial : ∃ X : P.oneMean, ∀ᵐ w ∂P.env, 0 ≤ X.val w := by
  have h : MemLp (fun _ : Forest Label => (1:ℝ)) 2 P.env := memLp_const _
  refine ⟨⟨h.toLp _,?_⟩,?_⟩
  case refine_2 =>
    filter_upwards [h.coeFn_toLp] with w hw
    exact hw.symm ▸ zero_le_one
  change (∫ w, h.toLp _ w ∂P.env) = 1
  rw [integral_congr_ae h.coeFn_toLp]
  simp

def step (Y : Forest Label → ℝ) := update (P.gain 0) Y ∘ split

lemma step_sub (Y Z : Forest Label → ℝ) : P.step (Y-Z) = P.step Y - P.step Z := by
  funext w
  simp only [step,Function.comp_apply,update,childSum,Pi.sub_apply,sum_sub_distrib,mul_sub]

lemma gain_mean : (∫ l, P.gain 0 l * l.1 ∂P.law) = 1 := by
  have e : 1 ≤ P.d*(1-P.s*0) := by simpa using P.hd.le
  have u := (P.coefficient e 1).eq
  have b := P.lt.trans P.hd
  simpa [purePower,sub_ne_zero.mpr (show P.d ≠ skipProb P.d P.s from b.ne')] using u

lemma step_mem (Z : P.oneMean) :
    MemLp (update (P.gain 0) Z.val) 2 (P.law.prod P.env) := by
  have q : 1 ≤ P.d*(1-P.s*0) := by simpa using P.hd.le
  let Y : Forest Label → ℝ := Z.val
  have h : MemLp Y 2 P.env := Lp.memLp _
  have m : Measurable Y := (Lp.stronglyMeasurable _).measurable
  have z : (∫ w, Y w ∂P.env) = 1 := Z.property
  have j : (∫ w, Y w - 1 ∂P.env) = 0 := by
    rw [integral_sub (h.integrable (by norm_num)) (integrable_const _),z]
    simp
  have a := (P.coefficient q 2).int
  have b := (lower_term (P := P) (D := P.d.toNNReal) (Real.coe_toNNReal P.d P.dp.le).symm.le q 0).1
  have u := update_mem P.law (m.sub measurable_const) j (j := 0)
    (by simpa using h.sub (memLp_const (1:ℝ))) (P.gain 0) a b
  have i := (P.count_moments (D := P.d.toNNReal) (Real.coe_toNNReal P.d P.dp.le).symm.le 2 0).1
  simp only [pow_zero,mul_one] at i
  have v : MemLp (fun l => P.gain 0 l * (l.1:ℝ)) (2:ℕ) P.law := by
    refine memLp_of_pow (by norm_num) (measurable_of_countable _) (i.mono'
      (measurable_of_countable _).aestronglyMeasurable (.of_forall fun l => ?_))
    have p := zero_lt_one.trans_le q
    have e : 0 ≤ P.gain 0 l := by unfold gain; positivity
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ q))) _
  have r := u.add (v.comp_measurePreserving (measurePreserving_fst (μ := P.law) (ν := P.env)))
  apply (show MemLp _ 2 _ from by simpa using r).ae_eq
  filter_upwards with l
  simp only [Pi.add_apply,Pi.sub_apply,Y,Function.comp_apply,update,childSum,sum_sub_distrib,sum_const,
    card_range,nsmul_eq_mul,mul_one]
  ring

lemma step_mean (Z : P.oneMean) : (∫ w, P.step Z.val w ∂P.env) = 1 := by
  have m := (Lp.stronglyMeasurable Z.val).measurable
  have a := (P.step_mem Z).integrable (by norm_num)
  simp only [step,Function.comp_apply,env]
  rw [← integral_map (root P.law).measurable.aemeasurable
    (measurable_update m _).aestronglyMeasurable,(root P.law).map_eq,integral_prod _ a,← P.gain_mean]
  apply integral_congr_ae
  filter_upwards with l
  have c := (children P.law m true).2
  have h (i) : Integrable (fun w => Z.val (childAt true i w)) P.env :=
    (c i).integrable_iff.mpr ((Lp.memLp Z.val).integrable (by norm_num))
  have e (i) : (∫ w, Z.val (childAt true i w) ∂P.env) = 1 :=
    (c i).integral_eq.trans Z.property
  simp only [update,childSum,integral_const_mul,integral_finsetSum _ (fun i _ => h i),e,
    sum_const,card_range,nsmul_eq_mul,mul_one]

lemma step_nonneg {Y : Forest Label → ℝ} (h : ∀ᵐ w ∂P.env, 0 ≤ Y w) :
    ∀ᵐ w ∂P.env, 0 ≤ P.step Y w := by
  have k := (readAt_preserving P.law Nat.succ_injective).quasiMeasurePreserving.ae
    (ae_all_iff.mpr fun i => (child_preserving P.law true i).quasiMeasurePreserving.ae h)
  filter_upwards [k] with w hw
  have g : 0 ≤ P.gain 0 (w 0) := by
    have t := P.dp
    simp only [gain,mul_zero,sub_zero,mul_one]
    positivity
  exact mul_nonneg g (sum_nonneg fun i _ => hw i)

lemma realization : ∃ Y : Forest Label → ℝ,
    Measurable Y ∧ MemLp Y 2 P.env ∧ (∫ w, Y w ∂P.env) = 1 ∧ (∀ᵐ w ∂P.env, 0 ≤ Y w) ∧ Y =ᵐ[P.env] P.step Y := by
  let : CompleteSpace P.oneMean := P.closed.completeSpace_coe
  obtain ⟨U,u0⟩ := P.initial
  have h (X : P.oneMean) : MemLp (P.step X.val) 2 P.env :=
    (P.step_mem X).comp_measurePreserving (root P.law)
  let T (X : P.oneMean) : P.oneMean :=
    ⟨(h X).toLp _,(integral_congr_ae (h X).coeFn_toLp).trans (P.step_mean X)⟩
  have ae (X) : (T X).val =ᵐ[P.env] P.step X.val := (h X).coeFn_toLp
  have e := Real.coe_toNNReal P.d P.dp.le
  obtain ⟨θ,τ,_,p,b,u⟩ := direct P.d.toNNReal (by rw [e]; exact P.hd) 0
  have A : ContractingWith ⟨1-2*τ,b.le⟩ T := by
    refine ⟨by change 1-2*τ < (1:ℝ); linarith,LipschitzWith.of_dist_le_mul fun X Y => ?_⟩
    have x := Lp.memLp X.val
    have y := Lp.memLp Y.val
    have m := (Lp.stronglyMeasurable X.val).measurable.sub (Lp.stronglyMeasurable Y.val).measurable
    have z : (∫ w, (⇑X.val - ⇑Y.val) w ∂P.env) = 0 := by
      simp only [Pi.sub_apply]
      rw [integral_sub (x.integrable (by norm_num)) (y.integrable (by norm_num)),
        show (∫ w, X.val w ∂P.env) = 1 from X.property,
        show (∫ w, Y.val w ∂P.env) = 1 from Y.property,sub_self]
    have v := u P e.symm.le 0 ⟨le_rfl,by positivity⟩ _ m z (by simpa using x.sub y)
    have E : (⇑(T X).val - ⇑(T Y).val) =ᵐ[P.env] P.step (⇑X.val - ⇑Y.val) := by
      rw [step_sub]
      exact (ae X).sub (ae Y)
    change dist (T X).val (T Y).val ≤ (1-2*τ)*dist X.val Y.val
    rw [Lp.dist_def,Lp.dist_def,eLpNorm_congr_ae E,toReal_eLpNorm,toReal_eLpNorm]
    simpa [weighted,step] using! v
  obtain ⟨X,H,L,_⟩ := A.exists_fixedPoint U (edist_ne_top _ _)
  have nn (n : ℕ) : ∀ᵐ w ∂P.env, 0 ≤ (T^[n] U).val w := by
    induction n with
    | zero => exact u0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      filter_upwards [P.step_nonneg ih,ae (T^[n] U)] with w a b
      exact a.trans_eq b.symm
  have t := (continuous_subtype_val.tendsto X).comp L
  obtain ⟨φ,_,v⟩ := (tendstoInMeasure_of_tendsto_Lp t).exists_seq_tendsto_ae
  refine ⟨X.val,(Lp.stronglyMeasurable _).measurable,Lp.memLp _,X.property,?_,?_⟩
  · filter_upwards [v,ae_all_iff.mpr nn] with w hw h₁
    exact ge_of_tendsto hw (.of_forall fun i => h₁ (φ i))
  have eX := ae X
  rwa [show T X = X from H] at eX

end SparseLaw.Slightly.ConditionalJet.Parameters
