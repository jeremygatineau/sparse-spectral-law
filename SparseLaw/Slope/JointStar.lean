module

public import SparseLaw.Slope.JointBudget
public import SparseLaw.Flow.Duplicate
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # A fixed gap on an event of three independent cuts -/
open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Joint
open Stationary.Tree
open Flow (gradCost rest Inside triCost)
variable {d : ℝ≥0} {q t u M : ℝ} {μ : Measure Mark} [IsProbabilityMeasure μ]

def hit (S : Set Mark) : Set Star :=
  ({2} ×ˢ ((fun z : ℕ → Mark => (z 0,z 1)) ⁻¹' (S ×ˢ S))) ×ˢ
    ({1} ×ˢ ((fun z : ℕ → Mark => z 0) ⁻¹' S))

lemma hit_meas {S : Set Mark} (m : MeasurableSet S) : MeasurableSet (hit S) :=
  ((measurableSet_singleton _).prod
    ((show Measurable (fun z : ℕ → Mark => (z 0,z 1)) by fun_prop) (m.prod m))).prod
    ((measurableSet_singleton _).prod (measurable_pi_apply 0 m))

lemma hit_mass {S : Set Mark} (m : MeasurableSet S) :
    (root d μ).real (hit S) = (poissonMeasure d).real {2} * (μ.real S*μ.real S) *
      ((poissonMeasure d).real {1} * μ.real S) := by
  have h : (envMeasure μ).map (fun z => (z 0,z 1)) = μ.prod μ := by
    have ind : IndepFun (fun z : ℕ → Mark => z 0) (fun z => z 1) (envMeasure μ) :=
      (indep_readAt μ (f := fun _ => 0) (g := fun _ => 1)
        (by simp)).comp (measurable_pi_apply 0) (measurable_pi_apply 0)
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
      (measurable_pi_apply 1).aemeasurable).mp ind]
    exact congrArg₂ Measure.prod (infinitePi_eval _ 0) (infinitePi_eval _ 1)
  have i : (envMeasure μ).map (fun z => z 0) = μ := infinitePi_eval _ 0
  rw [root,hit,measureReal_prod_prod,side,measureReal_prod_prod,measureReal_prod_prod,
    measureReal_def (μ := envMeasure μ),← Measure.map_apply
      (show Measurable (fun z : ℕ → Mark => (z 0,z 1)) by fun_prop) (m.prod m),h,
    ← measureReal_def,measureReal_prod_prod,measureReal_def (μ := envMeasure μ),
    ← Measure.map_apply (measurable_pi_apply 0) m,i]
  rfl

def region (t u M : ℝ) := Icc u M ×ˢ Ioc 0 t
lemma region_meas : MeasurableSet (region t u M) := measurableSet_Icc.prod measurableSet_Ioc

def level (d q x : ℝ) := q/(q+2*(x/d)^2)
def floor (d q u M : ℝ) := u*(u/d)/(d*(q+2*(M/d)^2))
def lower (d q t u M : ℝ) :=
  2/3 * floor d q u M * floor d q u M * (level d q t-level d q u)^2

variable (hd : 0 < (d:ℝ)) (hq : 0 < q) (ht : 0 < t) (hu : t < u)
include hd hq ht hu in
lemma lower_pos (M : ℝ) : 0 < lower d q t u M := by
  have p := ht.trans hu
  have g : level d q u < level d q t := by
    apply div_lt_div_of_pos_left hq (by positivity)
    have H := (div_lt_div_iff_of_pos_right hd).mpr hu
    nlinarith [div_pos ht hd]
  have l : 0 < floor d q u M := by unfold floor; positivity
  unfold lower
  have := sub_pos.mpr g
  positivity

include hd hq ht hu in
lemma star_cost {w : Star} (v : ValidRoot w) (e : w ∈ hit (region t u M)) :
    lower d q t u M ≤ row d q w := by
  obtain ⟨a,b⟩ := v.data hd hq
  obtain ⟨⟨n,h0,h1⟩,m,h2⟩ := e
  change w.1.1 = 2 at n
  change w.2.1 = 1 at m
  change w.1.2 0 ∈ Icc u M ×ˢ Ioc 0 t at h0
  change w.1.2 1 ∈ Icc u M ×ˢ Ioc 0 t at h1
  change w.2.2 0 ∈ Icc u M ×ˢ Ioc 0 t at h2
  have up := ht.trans hu
  have mp := up.trans_le (h0.1.1.trans h0.1.2)
  have U (f : Mark → ℝ) : total d f w.1 = (f (w.1.2 0)+f (w.1.2 1))/d := by
    simp [total,n,sum_range_succ]
  have V (f : Mark → ℝ) : total d f w.2 = f (w.2.2 0)/d := by simp [total,m]
  have A : u/d ≤ total d Prod.fst w.2 := by
    rw [V]; exact div_le_div_of_nonneg_right h2.1.1 hd.le
  have lo : q+2*(u/d)^2 ≤ den d q Prod.fst w := by
    rw [den,show 2*(u/d)^2 = ((u+u)/d)*(u/d) by ring]
    apply add_le_add le_rfl
    apply mul_le_mul _ A (by positivity) a.first
    rw [U]
    exact div_le_div_of_nonneg_right (add_le_add h0.1.1 h1.1.1) hd.le
  have bound (f : Mark → ℝ) (l : Data d q f w) (x : ℝ) (p : 0 < x)
      (i : f (w.1.2 0) ≤ x) (j : f (w.1.2 1) ≤ x) (k : f (w.2.2 0) ≤ x) :
      den d q f w ≤ q+2*(x/d)^2 := by
    rw [den,show 2*(x/d)^2 = ((x+x)/d)*(x/d) by ring]
    apply add_le_add le_rfl
    apply mul_le_mul _ _ l.second (by positivity)
    · rw [U]; exact div_le_div_of_nonneg_right (add_le_add i j) hd.le
    · rw [V]; exact div_le_div_of_nonneg_right k hd.le
  have top := bound _ a M mp h0.1.2 h1.1.2 h2.1.2
  have bot := bound _ b t ht h0.2.2 h1.2.2 h2.2.2
  have l : diag d q Prod.fst w ≤ level d q u :=
    div_le_div_of_nonneg_left hq.le (by positivity) lo
  have j : level d q t ≤ diag d q Prod.snd w :=
    div_le_div_of_nonneg_left hq.le b.positive bot
  have g : level d q u < level d q t := by
    apply div_lt_div_of_pos_left hq (by positivity)
    have H := (div_lt_div_iff_of_pos_right hd).mpr hu
    nlinarith [div_pos ht hd]
  have G := pow_le_pow_left₀ (sub_pos.mpr g).le (sub_le_sub j l) 2
  rw [show (diag d q Prod.snd w-diag d q Prod.fst w)^2 = (diag d q Prod.fst w-diag d q Prod.snd w)^2 by ring] at G
  have L i (k : u ≤ (w.1.2 i).1) : floor d q u M ≤ edge d q Prod.fst w i := by
    exact div_le_div₀ (mul_nonneg (a.out i) a.second)
      (mul_le_mul k A (by positivity) (a.out i)) (mul_pos hd a.positive)
      (mul_le_mul_of_nonneg_left top hd.le)
  have J i (k : 0 < (w.1.2 i).2) : 0 < edge d q Prod.snd w i := by
    have s : 0 < total d Prod.snd w.2 := by rw [V]; exact div_pos h2.2.1 hd
    exact div_pos (mul_pos k s) (mul_pos hd b.positive)
  have r (f : Mark → ℝ) (j : Data d q f w) :
      rest (diag d q f w,edge d q f w 0) = edge d q f w 1 := by
    have c := j.budget
    simp only [n,sum_range_succ,range_zero,sum_empty,zero_add] at c
    unfold rest; dsimp; linarith
  have f0 : 0 < floor d q u M := by unfold floor; positivity
  have ha : Inside (diag d q Prod.fst w,edge d q Prod.fst w 0) :=
    ⟨a.dg,f0.trans_le (L 0 h0.1.1),by rw [r _ a]; exact f0.trans_le (L 1 h1.1.1)⟩
  have hb : Inside (diag d q Prod.snd w,edge d q Prod.snd w 0) :=
    ⟨b.dg,J 0 h0.2.1,by rw [r _ b]; exact J 1 h1.2.1⟩
  have H := triple_coercive ha hb
  simp only [triCost,r _ a,r _ b] at H
  unfold row lower
  rw [n]
  simp only [sum_range_succ,range_zero,sum_empty,zero_add,← add_assoc]
  refine le_trans ?_ H
  have k : 0 ≤ 2/3 * edge d q Prod.fst w 0 := mul_nonneg (by norm_num) (a.en 0)
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (L 0 h0.1.1) (by norm_num))
    (L 1 h1.1.1) f0.le k) G (sq_nonneg _) (mul_nonneg k (a.en 1))

end SparseLaw.Slope.Joint
