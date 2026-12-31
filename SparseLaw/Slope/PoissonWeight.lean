module

public import SparseLaw.Slope.PoissonUpdate
public import SparseLaw.Slope.PoissonAxes
public import SparseLaw.Slope.SkipNormalize

@[expose] public section


/-! # A bounded harmonic test from the genuine branching output -/
open MeasureTheory Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open PoissonLaw Survival Stationary Skipped
local notation "E" => ENNReal.ofReal
variable (L : Lists)

lemma finite_weight {t : ℝ} (p : 0 ≤ t) : H L.d L.vertex t ≠ ∞ :=
  ((H_bound L.dp (L.vertex_pos.mono fun _ h => h.le) p).trans_lt ENNReal.ofReal_lt_top).ne

lemma weight_bound (u : ℝ) : (H L.d L.vertex (exp u)).toReal ≤ L.d :=
  ENNReal.toReal_le_of_le_ofReal L.dp.le
    (H_bound L.dp (L.vertex_pos.mono fun _ h => h.le) (exp_pos u).le)

lemma weight_change (u v : ℝ) :
    |(H L.d L.vertex (exp u)).toReal - (H L.d L.vertex (exp v)).toReal| ≤
      3*(L.d:ℝ)*|u-v| := by
  have le (x y : ℝ) : (H L.d L.vertex (exp x)).toReal ≤
      exp (3*|x-y|)*(H L.d L.vertex (exp y)).toReal := by
    have m : Measurable (fun z => E (LogInsert.kernel L.d (exp y) z)) := by unfold LogInsert.kernel; fun_prop
    have h : H L.d L.vertex (exp x) ≤ E (exp (3*|x-y|))*H L.d L.vertex (exp y) := by
      unfold H
      rw [← lintegral_const_mul _ m]
      apply lintegral_mono_ae
      filter_upwards [L.vertex_pos] with z p
      rw [← ENNReal.ofReal_mul (exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal
        ((Rel.exp_pair (x := x) (y := y) le_rfl).kernel_rel (abs_nonneg _) L.dp p.le).up
    have j := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (L.finite_weight (exp_pos _).le)) h
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le] at j
  have r : Rel (3*|u-v|) (H L.d L.vertex (exp u)).toReal (H L.d L.vertex (exp v)).toReal :=
    ⟨ENNReal.toReal_nonneg,ENNReal.toReal_nonneg,le u v,by rw [abs_sub_comm]; exact le v u⟩
  exact (r.diff (by positivity) (L.weight_bound _) (L.weight_bound _)).trans_eq (by ring)

def weight : Test := by
  let g := fun u => (H L.d L.vertex (exp u)).toReal
  have h : LipschitzWith (3*L.d) g := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    simpa only [Real.dist_eq,NNReal.coe_mul,NNReal.coe_ofNat] using L.weight_change u v
  exact C1.bounded g h.continuous (L.d:ℝ) fun u =>
    (Real.norm_of_nonneg ENNReal.toReal_nonneg).trans_le (L.weight_bound u)

lemma bounded_weight : Skipped.Bounded (3*L.d) L.weight :=
  ⟨by positivity,fun u => (abs_of_nonneg ENNReal.toReal_nonneg).trans_le
    ((L.weight_bound u).trans (by linarith [L.dp])),L.weight_change⟩

lemma conditioned (f : Fixed L.d L.q 0 L.withZero.law) :
    Conditioned L.d L.q L.withZero L.s L.z L.positive L.vertex := by
  refine ⟨L.split,L.surv,L.positive_split,(L.split.positive_inputs L.dp L.surv).choose_spec.2,
    L.split.recursion f L.positive_split,L.vertex_eq,?_,L.positive_split.radial L.hq⟩
  have e : L.z.law = L.direct.law := L.split.retain f L.positive_split
  exact (geometric_iff L.lt).mp (e.trans L.direct_eq)

end SparseLaw.Slope.LogInsert.Lists
