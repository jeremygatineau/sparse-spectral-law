module

public import SparseLaw.Slope.PoissonReadBound

@[expose] public section


/-! # The positive opposite list supplies the missing factor of survival -/
open MeasureTheory Set Real Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open Weak Slightly Inward Inward.Chart
variable (L : Lists) {B q x : ℝ} {k : ℕ}

def bothLive : Set Sums := ({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)
lemma live_mass : L.pair.real bothLive = L.s^2 := by
  rw [bothLive,pair,measureReal_prod_prod,probReal_compl_eq_one_sub (measurableSet_singleton _),
    L.atom_real,sub_sub_cancel,sq]

lemma radial_restrict (k : ℕ) (x : ℝ) :
    (∫ z, radialRead k L.d x z ∂L.pair) =
      ∫ z in bothLive, radialRead k L.d x z ∂L.pair := by
  rw [← integral_indicator (show MeasurableSet bothLive from
    (measurableSet_singleton _).compl.prod (measurableSet_singleton _).compl)]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  by_cases h : z ∈ bothLive
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h]
  have a : z.1*z.2 = 0 := by
    simp only [bothLive,mem_prod,mem_compl_iff,mem_singleton_iff] at h
    exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr fun b => Classical.byContradiction fun c => h ⟨b,c⟩)
  simp [radialRead,a]

def radialMass : ℕ → ℝ
  | 0 => L.s^2
  | 1 => 1-(1-L.s)^2
  | _+2 => 1

def radialCharge (m : ℕ) :=
  ((L.d:ℝ)*L.s)^m / ((L.d:ℝ)-1)^2 * L.radialMass m

lemma radial_meas_mass (P : LogProb) (m : ℕ) :
    (if m = 0 then (L.atLaw P).pair.restrict bothLive else (L.atLaw P).residual m).real univ =
      L.radialMass m := by
  match m with
  | 0 => simp only [↓reduceIte,Measure.real,Measure.restrict_apply_univ,radialMass]; exact (L.atLaw P).live_mass
  | 1 => exact (L.atLaw P).mass
  | n+2 => simp [residual,radialMass]

theorem radialJ_bound (b : 0 < B) (a : interior L.d B q x)
    (P : LogProb) (ps : List Ranked) (k : ℕ) :
    |L.radialJ k x P (ps.map Prod.fst)| ≤
      (L.radialCharge ps.length*2^ps.length*B^k*ratioCost (2^(k+order ps)) (k+order ps))*size ps := by
  let T := L.atLaw P
  let μ := if ps.length = 0 then T.pair.restrict bothLive else T.residual ps.length
  have : IsFiniteMeasure μ := by unfold μ; split <;> infer_instance
  have m : ∀ᵐ z ∂μ, 0 ≤ z.1 ∧ 0 ≤ z.2 := by
    unfold μ
    split
    · exact ae_restrict_of_ae T.pair_nn
    exact T.residual_nn _
  let M := B^k*ratioCost (2^(k+order ps)) (k+order ps)*size ps
  have dp := L.dp
  have sp := L.hs
  rw [radialJ,List.length_map,choices_eq,abs_mul,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (choices_bound (M := M*μ.real univ) ps _ ?_)
    (by positivity)).trans_eq ?_
  · intro w h
    simp only [reset_eq]
    have e : (∫ z, applySlots L.d (radialRead k L.d x) w z
          ∂(if ps.length = 0 then T.pair else T.residual ps.length)) =
        ∫ z, applySlots L.d (radialRead k L.d x) w z ∂μ := by
      unfold μ
      split
      · rename_i t
        have v : w = [] := List.length_eq_zero_iff.mp (by simpa [← h] using t)
        subst w
        exact T.radial_restrict k x
      rfl
    rw [e,← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const (C := M) ?_
    filter_upwards [m] with z v
    simpa only [Real.norm_eq_abs,M,rank_eq,size_eq,h] using
      assigned_radial w L.hd v.1 v.2 b a k
  rw [radialCharge,← L.radial_meas_mass P]
  unfold M μ T
  ring

end SparseLaw.Slope.LogInsert.Lists
