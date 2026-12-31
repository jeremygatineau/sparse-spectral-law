module

public import SparseLaw.Slope.ConditionalJetGain
public import SparseLaw.Slope.ConditionalJetZero
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Strong derivatives of the skipped length factor on the common tree -/
open MeasureTheory Set Filter Topology Asymptotics
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet.Parameters
open Stationary.Tree
variable (P : Parameters) {x y D : ℝ}

def widths (D : ℝ) := Icc (0:ℝ) (1/(8*D))
def priceBound (D : ℝ) (n : ℕ) := (n.factorial:ℝ)*(8*D/3)^n

lemma jet_at (cap : P.d ≤ D) (hx : x ∈ widths D) (n : ℕ) (l : Label) :
    HasDerivAt (fun v => P.jet n v l) (P.jet (n+1) x l) x := by
  have v := (purePower_bound P.hd cap P.hs P.eq hx (le_refl 2)).1
  exact P.jet_deriv (by linarith only [v,P.hd]) _ _

lemma jet_lip (cap : P.d ≤ D) (hx : x ∈ widths D) (hy : y ∈ widths D) (n : ℕ) (l : Label) :
    |P.jet n y l - P.jet n x l| ≤ priceBound D (n+1)*|y-x| :=
  (convex_Icc (0:ℝ) (1/(8*D))).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ hz => (P.jet_at cap hz n l).hasDerivWithinAt)
    (fun _ hz => P.jet_bound cap hz (n+1) l) hx hy

lemma jet_error (cap : P.d ≤ D) (hx : x ∈ widths D) (hy : y ∈ widths D) (n : ℕ) (l : Label) :
    |P.jet n y l - P.jet n x l - (y-x)*P.jet (n+1) x l| ≤ priceBound D (n+2)*|y-x| * |y-x| := by
  have p := P.dp.trans_le cap
  have sub := Set.uIcc_subset_Icc hx hy
  have h := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun v => P.jet n v l - (v-x)*P.jet (n+1) x l)
    (f' := fun v => P.jet (n+1) v l - P.jet (n+1) x l)
    (C := priceBound D (n+2)*|y-x|)
    (fun z hz => ((P.jet_at cap (sub hz) n l).sub
      (((hasDerivAt_id' z).sub_const x).mul_const (P.jet (n+1) x l))).hasDerivWithinAt.congr_deriv
        (by simp))
    (fun z hz => (P.jet_lip cap hx (sub hz) (n+1) l).trans
      (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hz) (by unfold priceBound; positivity)))
    left_mem_uIcc right_mem_uIcc
  simpa only [sub_self,zero_mul,sub_zero,Real.norm_eq_abs,sub_right_comm] using h

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

def lpJet (n : ℕ) (x : ℝ) : Lp ℝ p P.env := by
  classical
  let f := fun w : Forest Label => P.jet n x (w 0)
  exact if h : MemLp f p P.env then h.toLp _ else 0

omit [Fact (1 ≤ p)] in
lemma lpJet_ae (cap : P.d ≤ D) (hx : x ∈ widths D) (n : ℕ) :
    P.lpJet p n x =ᵐ[P.env] fun w => P.jet n x (w 0) := by
  have m : Measurable (fun w : Forest Label => P.jet n x (w 0)) :=
    (measurable_of_countable (P.jet n x)).comp (measurable_pi_apply 0)
  have h : MemLp (fun w : Forest Label => P.jet n x (w 0)) p P.env :=
    MemLp.of_bound m.aestronglyMeasurable (priceBound D n) (.of_forall fun w => P.jet_bound cap hx n _)
  simpa only [lpJet,dite_eq_left h] using h.coeFn_toLp

omit [Fact (1 ≤ p)] in
lemma lpJet_bound (cap : P.d ≤ D) (hx : x ∈ widths D) (n : ℕ) :
    ‖P.lpJet p n x‖ ≤ priceBound D n := by
  have q := P.dp.trans_le cap
  have b : ∀ᵐ w ∂P.env, ‖P.lpJet p n x w‖ ≤ priceBound D n :=
    (P.lpJet_ae p cap hx n).mono fun w h => by rw [h]; exact P.jet_bound cap hx n _
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (by unfold priceBound; positivity) b

lemma lpJet_deriv (cap : P.d ≤ D) (hx : x ∈ widths D) (n : ℕ) :
    HasDerivWithinAt (P.lpJet p n) (P.lpJet p (n+1) x) (widths D) x := by
  have q := P.dp.trans_le cap
  have h : Tendsto (fun y => priceBound D (n+2)*|y-x|) (𝓝[widths D] x) (𝓝 0) := by
    have u : Tendsto (fun y : ℝ => y) (𝓝[widths D] x) (𝓝 x) := nhdsWithin_le_nhds
    simpa using (u.sub_const x).abs.const_mul (priceBound D (n+2))
  rw [hasDerivWithinAt_iff_isLittleO]
  refine IsLittleO.of_bound fun ε he => ?_
  filter_upwards [self_mem_nhdsWithin,h.eventually (gt_mem_nhds he)] with y hy b
  have e : ∀ᵐ w ∂P.env, ‖(P.lpJet p n y - P.lpJet p n x - (y-x) • P.lpJet p (n+1) x) w‖ ≤
      ε * ‖y-x‖ := by
    filter_upwards [Lp.coeFn_sub (P.lpJet p n y - P.lpJet p n x) ((y-x) • P.lpJet p (n+1) x),
      Lp.coeFn_sub (P.lpJet p n y) (P.lpJet p n x),Lp.coeFn_smul (y-x) (P.lpJet p (n+1) x),
      P.lpJet_ae p cap hy n,P.lpJet_ae p cap hx n,P.lpJet_ae p cap hx (n+1)]
      with w f g j u v r
    rw [f,Pi.sub_apply,g,Pi.sub_apply,j,Pi.smul_apply,smul_eq_mul,u,v,r]
    exact (P.jet_error cap hx hy n _).trans (mul_le_mul_of_nonneg_right b.le (abs_nonneg _))
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (by positivity) e

lemma lpJet_smooth (cap : P.d ≤ D) (n k : ℕ) :
    ContDiffOn ℝ k (P.lpJet p n) (widths D) := by
  have a := P.dp.trans_le cap
  have u : UniqueDiffOn ℝ (widths D) := uniqueDiffOn_Icc (by positivity)
  induction k generalizing n with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hx => (P.lpJet_deriv p cap hx n).continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin u]
    exact ⟨fun _ hx => (P.lpJet_deriv p cap hx n).differentiableWithinAt,by simp,
      (ih (n+1)).congr fun x hx => (P.lpJet_deriv p cap hx n).derivWithin (u x hx)⟩

end SparseLaw.Slightly.ConditionalJet.Parameters
