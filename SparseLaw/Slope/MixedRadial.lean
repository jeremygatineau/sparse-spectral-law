module

public import SparseLaw.Slope.PrimitiveMaps
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import SparseLaw.Slope.CubicLipschitz

@[expose] public section


/-! # Signed insertion into a function of the sum of log marks

The cost of each insertion is exactly the order of its primitive test.
The remaining derivatives can be used on a further independent mark. -/
open MeasureTheory Set Real Filter
noncomputable section
namespace SparseLaw.Slope.LogInsert.Weak

structure LogPair where
  μ : Measure ℝ
  ν : Measure ℝ
  left : IsProbabilityMeasure μ
  right : IsProbabilityMeasure ν
  first : Integrable (fun x => x) μ
  second : Integrable (fun x => x) ν

attribute [instance] LogPair.left LogPair.right

namespace LogPair
variable (P : LogPair) {f : ℝ → ℝ} {M : ℝ} {n k : ℕ}

def delta (n : ℕ) := centre n P.ν - centre n P.μ
def insert (f : ℝ → ℝ) (x : ℝ) :=
  (∫ y, f (x+y) ∂P.ν) - ∫ y, f (x+y) ∂P.μ

lemma test (s : SmoothBound (n+2) f M) :
    |(∫ y, f y ∂P.ν) - ∫ y, f y ∂P.μ| ≤ M * ‖P.delta n‖ := by
  apply le_of_forall_pos_le_add
  intro ε p
  let K := M + ε / (‖P.delta n‖+1)
  have q : 0 < K := add_pos_of_nonneg_of_pos s.nn (by positivity)
  have b := s.prime.mono (show M ≤ K from le_add_of_nonneg_right (by positivity))
  let t := scale q (k := b.toC1) b
  have r (u : ℝ) : K * anti t.k.val u = f u - f 0 :=
    (unscale q (k := b.toC1) b u).trans (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v _ => s.diff v) (s.prime.smooth.continuous.intervalIntegrable _ _))
  have a (ρ : Measure ℝ) [IsFiniteMeasure ρ] : Integrable f ρ :=
    .of_bound s.smooth.continuous.aestronglyMeasurable M (.of_forall s.val)
  have e : K * eval t (P.delta n) = (∫ y, f y ∂P.ν) - ∫ y, f y ∂P.μ := by
    simp only [delta,map_sub,centred P.first,centred P.second,mul_sub,← integral_const_mul,r,
      integral_sub (a _) (integrable_const _),integral_const,probReal_univ,one_smul]
    ring
  rw [← e,abs_mul,abs_of_pos q]
  refine (mul_le_mul_of_nonneg_left (eval_norm t _) q.le).trans ?_
  unfold K
  rw [add_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (show 0 ≤ ε / (‖P.delta n‖+1) by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity)))

lemma translate (s : SmoothBound k f M) (x : ℝ) :
    SmoothBound k (fun y => f (x+y)) M := by
  refine ⟨s.smooth.comp (contDiff_const.add contDiff_id),fun j h y => ?_⟩
  rw [iteratedDeriv_comp_const_add]
  exact s.bound j h _

lemma insert_deriv (s : SmoothBound (k+1) f M) (x : ℝ) :
    HasDerivAt (P.insert f) (P.insert (deriv f) x) x := by
  have d (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      HasDerivAt (fun u => ∫ y, f (u+y) ∂ρ) (∫ y, deriv f (x+y) ∂ρ) x := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u y => f (u+y)) (F' := fun u y => deriv f (u+y))
      (bound := fun _ => M) (s := univ) univ_mem
      (.of_forall fun u => (translate s u).smooth.continuous.aestronglyMeasurable)
      (.of_bound (translate s x).smooth.continuous.aestronglyMeasurable M
        (.of_forall (translate s x).val))
      (translate s.prime x).smooth.continuous.aestronglyMeasurable
      (.of_forall fun y u _ => s.prime.val _) (integrable_const _) ?_).2
    exact .of_forall fun y u _ => by
      simpa using! (s.diff (u+y)).comp u ((hasDerivAt_id' u).add_const y)
  exact (d P.ν).sub (d P.μ)

theorem insert_bound (s : SmoothBound (n+2+k) f M) :
    SmoothBound k (P.insert f) (M * ‖P.delta n‖) := by
  induction k generalizing f with
  | zero =>
    exact SmoothBound.zero (continuous_iff_continuousAt.mpr fun x =>
      (P.insert_deriv s x).continuousAt) (fun x => P.test (translate s x))
  | succ k ih =>
    exact SmoothBound.step (fun x => P.test (translate
      (s.restrict (show n+2 ≤ n+2+(k+1) by omega)) x)) (P.insert_deriv s) (ih s.prime)

theorem two_insert (Q : LogPair) (s : SmoothBound (n+2+(k+2)) f M) (x : ℝ) :
    |Q.insert (P.insert f) x| ≤ M * ‖P.delta n‖ * ‖Q.delta k‖ :=
  Q.test (translate (P.insert_bound s) x)

end LogPair
end SparseLaw.Slope.LogInsert.Weak

end

/-! # The critical radial functional on two signed inputs -/
open MeasureTheory Set Real Filter Topology
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Cubic
open Slightly Weak

def share (t : ℝ) : ℝ := exp t / (1 + exp t)

lemma share_range (t : ℝ) : |share t| ≤ 1 := by
  unfold share
  rw [abs_of_pos (by positivity)]
  exact (div_le_one (by positivity)).mpr (by linarith)

lemma share_deriv (t : ℝ) : HasDerivAt share (share t + (-1) * (share t * share t)) t := by
  refine ((hasDerivAt_exp t).div ((hasDerivAt_exp t).const_add 1) (by positivity)).congr_deriv ?_
  unfold share
  field_simp
  ring

def shareCost : ℕ → ℝ
  | 0 => 1
  | k+1 => max 1 (shareCost k + 2^k * shareCost k * shareCost k)

lemma share_smooth (k : ℕ) : SmoothBound k share (shareCost k) := by
  induction k with
  | zero => exact SmoothBound.zero (continuous_iff_continuousAt.mpr fun t =>
      (share_deriv t).continuousAt) share_range
  | succ k ih =>
    refine SmoothBound.step (fun t => (share_range t).trans (le_max_left _ _)) share_deriv
      ((ih.add ((ih.mul ih).scale (-1))).mono ?_)
    rw [abs_neg,abs_one,one_mul]
    exact le_max_right _ _

def radialPair (μ ν : Measure ℝ) := ∫ u, ∫ v, share (u+v) ∂ν ∂μ

lemma share_int (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Integrable (fun z : ℝ × ℝ => share (z.1+z.2)) (μ.prod ν) :=
  .of_bound ((share_smooth 0).smooth.continuous.comp
    (continuous_fst.add continuous_snd)).aestronglyMeasurable 1 (.of_forall fun _ => share_range _)

lemma radial_swap (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    radialPair μ ν = radialPair ν μ := by
  rw [radialPair,radialPair,← integral_prod _ (share_int μ ν),← integral_prod _ (share_int ν μ),
    ← integral_prod_swap]
  exact integral_congr_ae (.of_forall fun z => congrArg share (add_comm _ _))

lemma radial_mixed (P Q : LogPair) (n k : ℕ) :
    |radialPair Q.ν P.ν - radialPair Q.ν P.μ - (radialPair Q.μ P.ν - radialPair Q.μ P.μ)| ≤
      shareCost (n+2+(k+2)) * ‖P.delta n‖ * ‖Q.delta k‖ := by
  have e (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      (∫ u, P.insert share u ∂ρ) = radialPair ρ P.ν - radialPair ρ P.μ :=
    integral_sub (share_int ρ P.ν).integral_prod_left (share_int ρ P.μ).integral_prod_left
  have h := P.two_insert (n := n) (k := k) Q (share_smooth _) 0
  change |(∫ u, P.insert share (0+u) ∂Q.ν) - ∫ u, P.insert share (0+u) ∂Q.μ| ≤ _ at h
  simpa only [zero_add,e] using h

def logLive (x : Axis) := (live x).map lg
instance (x : Axis) : IsProbabilityMeasure (logLive x) :=
  (Measure.isProbabilityMeasure_map_iff lg_meas.aemeasurable).mpr inferInstance

lemma live_tame (x : Axis) : Tame (live x) := (fix_fixed x.property).tame

lemma profile_pair (x : Axis) : G x.val = 4 * radialPair (logLive x) (logLive x) := by
  rw [radialPair,← integral_prod _ (share_int _ _),logLive,Measure.map_prod_map _ _ lg_meas lg_meas,
    integral_map (f := fun z : ℝ × ℝ => share (z.1+z.2)) (lg_meas.prodMap lg_meas).aemeasurable
      ((share_smooth 0).smooth.continuous.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable]
  unfold G
  apply congrArg (fun y : ℝ => 4*y)
  apply integral_congr_ae
  have l : ∀ᵐ z ∂(live x).prod (live x), Live z.1 ∧ Live z.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (live_tame x).ne).and
    (Measure.quasiMeasurePreserving_snd.ae (live_tame x).ne)
  filter_upwards [l] with z h
  change fl z.1 z.2 = share (lg z.1 + lg z.2)
  rw [share,exp_add,lg,lg,exp_log (ENNReal.toReal_pos h.1.1 h.1.2),
    exp_log (ENNReal.toReal_pos h.2.1 h.2.2)]
  rfl

def increment (x y : Axis) : LogPair :=
  ⟨logLive x,logLive y,inferInstance,inferInstance,map_moment (live_tame x).int,
    map_moment (live_tame y).int⟩

theorem profile_remainder (x y : Axis) (n k : ℕ) :
    |G y.val - G x.val - 8 * (radialPair (logLive x) (logLive y) -
      radialPair (logLive x) (logLive x))| ≤
    4 * (shareCost (n+2+(k+2)) * ‖input n (live y) - input n (live x)‖ *
      ‖input k (live y) - input k (live x)‖) := by
  have h := radial_mixed (increment x y) (increment x y) n k
  simp only [increment,radial_swap (logLive y) (logLive x)] at h
  rw [profile_pair,profile_pair]
  have e (a b c : ℝ) : |4*a - 4*c - 8*(b-c)| = 4*|a-b-(b-c)| := by
    rw [show 4*a - 4*c - 8*(b-c) = 4*(a-b-(b-c)) by ring,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 4)]
  rw [e]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

end SparseLaw.Slope.LogInsert.Cubic

end
