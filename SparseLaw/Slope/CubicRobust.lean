module

public import SparseLaw.Slope.BranchControl
public import SparseLaw.Slope.SkippedPairs

@[expose] public section


/-! # A common estimate from approximation by the two residual pairs -/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert

lemma Skipped.Perturb.mass {P R : Skipped} {e : ℝ} (h : P.Perturb R e) (s : e ≤ 1) :
    P.branch.mass ≤ 5 := by
  obtain ⟨μ,ν,_,_,a,_⟩ := h.laws
  have j := (abs_le.mp (a.error zero_le_one (fun _ => 1) measurable_const
    (fun _ _ _ => abs_one.le))).2
  simp only [Skipped.twoCases,integral_const,smul_eq_mul,probReal_univ,one_mul,mul_one] at j
  change (P.both univ).toReal ≤ 5
  rw [Skipped.both,add_apply,Measure.map_apply (Skipped.mt _) MeasurableSet.univ,
    Measure.map_apply (Skipped.mt _) MeasurableSet.univ,preimage_univ,preimage_univ,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  unfold Measure.real at j
  linarith

namespace Cubic
open Slightly Skipped
variable {a : ℝ} {ν : Measure ℝ≥0∞} [IsProbabilityMeasure ν]

lemma weight_lip (u v : ℝ) : |weight ν u - weight ν v| ≤ 3*|u-v| := by
  change |mean (mix ν) (exp u) - mean (mix ν) (exp v)| ≤ _
  unfold mean
  rw [← integral_sub (ikern (exp_pos u).le) (ikern (exp_pos v).le),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 3*|u-v|) ?_).trans_eq (by simp)
  refine .of_forall fun y => ?_
  have i := Rel.exp_pair (x := u) (y := v) le_rfl
  have p := ENNReal.toReal_nonneg (a := y)
  simpa using (i.kernel_rel (abs_nonneg _) one_pos p).diff (by positivity)
    (kernel_bound (exp_pos _).le p).2 (kernel_bound (exp_pos _).le p).2

lemma gauge_lip (u v : ℝ) : |gauge u - gauge v| ≤ 4*|u-v| := by
  have i := Rel.exp_pair (x := u) (y := v) le_rfl
  exact (i.W_diff (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

lemma bounded_weight {b : ℝ} (p : 0 < b) :
    Skipped.Bounded (3+4*b) (weight ν + b • gauge) := by
  refine ⟨by positivity,fun u => ?_,fun u v => ?_⟩
  · change |weight ν u + b * gauge u| ≤ _
    have h : |weight ν u| ≤ 1 := mean_le (ν := mix ν) (exp_pos u).le
    have j : |gauge u| ≤ 3 := by
      obtain ⟨m,k⟩ := W_bounds (by norm_num : (0:ℝ) ≤ 2) (exp_pos u).le
      change |W 2 (exp u)| ≤ _
      rw [abs_of_nonneg (zero_le_one.trans m)]
      linarith
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos p]
    linarith only [h,mul_le_mul_of_nonneg_left j p.le,p]
  · change |weight ν u + b*gauge u - (weight ν v + b*gauge v)| ≤ _
    have m : |b*gauge u - b*gauge v| ≤ b*(4*|u-v|) := by
      rw [← mul_sub,abs_mul,abs_of_pos p]
      exact mul_le_mul_of_nonneg_left (gauge_lip u v) p.le
    exact (Probe.sum_error (weight_lip u v) m).1.trans_eq (by ring)

lemma bounded_unit {f : C1} (h : ‖f‖ ≤ 1) : Skipped.Bounded 1 f.val := by
  refine ⟨zero_le_one,fun u => (f.val.norm_coe_le_norm _).trans (f.val_le.trans h),fun u v => ?_⟩
  simpa [Real.dist_eq] using (C1.lip h).dist_le_mul u v

theorem robust_bounds (F : Fixed a ν) :
    ∃ ε > (0:ℝ), ∃ C > (0:ℝ), ∃ A : (data a ν).branch.Loss, ∀ Q : Skipped,
      Q.Perturb (data a ν) ε → Q.branch.Controlled C ∧ Q.branch.mass ≤ 5 ∧
        ∀ u, Q.branch.J A.w u ≤ A.w u - A.δ/2 := by
  let P := (data a ν).branch
  obtain ⟨D,d⟩ := drift_weight F
  obtain ⟨B⟩ := opposite F
  obtain ⟨A,b,p,e⟩ := P.loss_weight D (harmonic F)
  rw [d] at e
  have l : Skipped.Bounded (3+4*b) A.w := e.symm ▸ bounded_weight p
  obtain ⟨η,h,j⟩ := P.control (Ξ := Bool × Residual) D (P.trivial D (harmonic F) B) A 5
  have t := A.dp
  let ε := min 1 (min (η/114) (A.δ/2/(114*(3+4*b))))
  have m : ε ≤ 1 ∧ ε ≤ η/114 ∧ ε ≤ A.δ/2/(114*(3+4*b)) :=
    ⟨min_le_left _ _,le_min_iff.mp (min_le_right _ _)⟩
  refine ⟨ε,by unfold ε; positivity,_,inv_pos.mpr h,A,fun Q k => ?_⟩
  suffices a : P.Near A Q.branch 5 η from ⟨j _ a,a.1,a.2.1⟩
  refine ⟨k.mass m.1,fun u => ?_,fun f z u => ?_⟩
  · have v := (abs_le.mp (k.compare l true u)).2
    rw [observe_J,observe_J] at v
    have i := (le_div_iff₀ (by positivity : 0 < 114*(3+4*b))).mp m.2.2
    linarith only [A.loss u,v,i]
  · have v := k.compare (bounded_unit z) false u
    rw [observe_L,observe_L] at v
    exact v.trans (by linarith only [(le_div_iff₀ (by norm_num : (0:ℝ) < 114)).mp m.2.1])

theorem robust (F : Fixed a ν) :
    ∃ ε > (0:ℝ), ∃ C > (0:ℝ), ∀ Q : Skipped, Q.Perturb (data a ν) ε →
      Q.branch.Controlled C := by
  obtain ⟨ε,p,C,k,A,h⟩ := robust_bounds F
  exact ⟨ε,p,C,k,fun Q j => (h Q j).1⟩

end Cubic
end SparseLaw.Slope.LogInsert
