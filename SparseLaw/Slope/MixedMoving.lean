module

public import SparseLaw.Slope.PrimitiveAdjoint
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import SparseLaw.Slope.CubicRemainder
public import SparseLaw.Slope.CubicLipschitz

@[expose] public section


/-! # Strong convergence of the adjoints from convergence on points -/
open Set Filter Topology
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Weak

variable {ι : Type} {l : Filter ι} {n : ℕ}

theorem strong_of_points (F : ι → Samples n →L[ℝ] Samples n)
    (G : Samples n →L[ℝ] Samples n) {M : ℝ} (p : 0 ≤ M)
    (b : ∀ i σ, ‖F i σ‖ ≤ M * ‖σ‖)
    (h : ∀ x, Tendsto (fun i => F i (sample n x)) l (𝓝 (G (sample n x))))
    (σ : Law n) : Tendsto (fun i => F i σ.val) l (𝓝 (G σ.val)) := by
  let S : Submodule ℝ (Samples n) :=
    { carrier := {v | Tendsto (fun i => F i v) l (𝓝 (G v))}
      zero_mem' := by simp; exact tendsto_const_nhds
      add_mem' := by
        intro u v a c
        simp only [mem_ofPred_eq,map_add] at *
        exact a.add c
      smul_mem' := by
        intro r u a
        simp only [mem_ofPred_eq,map_smul] at *
        exact tendsto_const_nhds.smul a }
  have e : Equicontinuous (fun i v => F i v) := by
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ ⟨M,p⟩
    intro i
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact b i _
  have t : space n ≤ S := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      exact h x
    exact e.isClosed_setOfPred_tendsto G.continuous
  exact t σ.property

end SparseLaw.Slope.LogInsert.Weak

end

/-! # Moving the critical inverse

Polarization gives continuity in speed on each point difference.
Symmetry moves a change of residual law into the input slot. Uniform
operator bounds then give strong convergence on the whole completion. -/
open MeasureTheory Set Real Filter Topology
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Cubic
open Slightly Weak
variable {μ ν κ ρ : Measure ℝ≥0∞} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ]

def lawAction (n : ℕ) (a : ℝ) (μ : Measure ℝ≥0∞) [IsProbabilityMeasure μ] :=
  ((data a μ).transport n).adjoint

def actionBound (n : ℕ) := 1 + Branch.actionCost (n+1)
  (Classical.choose (Skipped.powers (n+1))) (4/3+4/3)

lemma action_cost (n : ℕ) (a : ℝ) (μ : Measure ℝ≥0∞) [IsProbabilityMeasure μ] :
    ((data a μ).transport n).M = actionBound n := by
  have e : (data a μ).branch.mass = 4/3+4/3 := by
    change ((data a μ).both univ).toReal = _
    rw [Skipped.both,add_apply,Measure.map_apply (Skipped.mt _) MeasurableSet.univ,
      Measure.map_apply (Skipped.mt _) MeasurableSet.univ,preimage_univ,preimage_univ,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact congrArg₂ (· + ·) (residual_mass a μ) (residual_mass a μ)
  unfold Skipped.transport Branch.Powers.acts actionBound
  simp only [e]

lemma action_norm (n : ℕ) (a : ℝ) (μ : Measure ℝ≥0∞) [IsProbabilityMeasure μ] (σ : Law n) :
    ‖lawAction n a μ σ‖ ≤ actionBound n * ‖σ‖ := by
  rw [← action_cost n a μ]
  exact Branch.Acts.estimate _ _

lemma move_input (n : ℕ) (a : ℝ) (h : Tame μ) (j : Tame ν) (k : Tame κ) (r : Tame ρ) :
    lawAction n a (mid μ ν) (input n ρ-input n κ) - lawAction n a μ (input n ρ-input n κ) =
    (1/2:ℝ) • (lawAction n a ρ (input n ν-input n μ) - lawAction n a κ (input n ν-input n μ)) := by
  apply Weak.ext
  intro f
  simp only [map_sub (eval f),map_smul,smul_eq_mul,lawAction]
  have tm : Tame (mid μ ν) := between_tame h j _
  rw [direction a r tm k,direction a r h k,direction a j r h,
    direction a j k h,exchange a _ ρ (mid μ ν),exchange a _ κ (mid μ ν),mid,
    bilinear a _ h j r (by constructor <;> norm_num),bilinear a _ h j k (by constructor <;> norm_num),
    exchange a _ ρ μ,exchange a _ κ μ]
  ring

lemma speed_continuous (n : ℕ) (h : Tame μ) (j : Tame ν) :
    Continuous (fun a => lawAction n a μ (input n ν-input n μ)) := by
  have c (ρ : Measure ℝ≥0∞) [IsProbabilityMeasure ρ] (t : Tame ρ) :
      Continuous (fun a => input n (output a ρ)) := by
    apply LipschitzWith.continuous (K := 1)
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_eq_norm,NNReal.coe_one,one_mul,Real.dist_eq]
    exact (price_change t n b a).trans (by linarith [abs_nonneg (a-b)])
  have e (a : ℝ) : lawAction n a μ (input n ν-input n μ) =
      (4:ℝ) • input n (output a (mid μ ν)) - (3:ℝ) • input n (output a μ) -
        input n (output a ν) := by
    rw [mid,quadratic a n h j (by constructor <;> norm_num)]
    unfold lawAction
    module
  simp_rw [e]
  exact (((c (mid μ ν) (between_tame h j (1/2))).const_smul (4:ℝ)).sub
    ((c _ h).const_smul (3:ℝ))).sub (c _ j)

lemma speed_difference (n : ℕ) (h : Tame μ) (k : Tame κ) (r : Tame ρ) :
    Continuous (fun a => lawAction n a μ (input n ρ-input n κ)) := by
  simpa only [Pi.sub_def,← map_sub,sub_sub_sub_cancel_right] using
    (speed_continuous n h r).sub (speed_continuous n h k)

lemma atom_input (n : ℕ) (x : ℝ) :
    ∃ ρ : Measure ℝ≥0∞, IsProbabilityMeasure ρ ∧ Tame ρ ∧ input n ρ = point n x := by
  let X := ENNReal.ofReal (exp x)
  have v : Live X := ⟨(ENNReal.ofReal_pos.mpr (exp_pos _)).ne',ENNReal.ofReal_ne_top⟩
  have e : lg X = x := by rw [lg,ENNReal.toReal_ofReal (exp_pos _).le,log_exp]
  refine ⟨Measure.dirac X,inferInstance,⟨by simpa using v,integrable_dirac (by simp)⟩,?_⟩
  rw [input,centre,integral_map lg_meas.aemeasurable (point_cont n).stronglyMeasurable.aestronglyMeasurable,integral_dirac,e]

lemma input_cont (n : ℕ) (x : Axis) :
    Tendsto (fun y : Axis => input n (live y)) (𝓝 x) (𝓝 (input n (live x))) := by
  obtain ⟨C,_,h⟩ := lipschitz x
  have q : Tendsto (fun y : Axis => (x,y)) (𝓝 x) (𝓝 (x,x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have l := (((continuous_subtype_val.tendsto x).sub_const x.val).abs.div_const 3).const_mul (C n)
  simp only [sub_self,abs_zero,zero_div,mul_zero] at l
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) ((q.eventually h).mono fun _ t => t n) l


def moving (x y : Axis) (n : ℕ) := (data (y.val-1) (mid (live x) (live y))).transport n

lemma change_at_point (x : Axis) (n : ℕ) (u : ℝ) :
    Tendsto (fun y : Axis => (moving x y n).adjoint (point n u)) (𝓝 x)
      (𝓝 (lawAction n (x.val-1) (live x) (point n u))) := by
  obtain ⟨ρ,i,r,e⟩ := atom_input n u
  obtain ⟨κ,j,k,d⟩ := atom_input n 0
  have z : point n 0 = 0 := by apply Weak.ext; simp
  have E : point n u = input n ρ-input n κ := by rw [e,d,z,sub_zero]
  rw [E]
  have t (y : Axis) : Tame (live y) := (fix_fixed y.property).tame
  have b (τ : Measure ℝ≥0∞) [IsProbabilityMeasure τ] :
      Tendsto (fun y : Axis => lawAction n (y.val-1) τ (input n (live y)-input n (live x)))
        (𝓝 x) (𝓝 0) := by
    have l := ((input_cont n x).sub_const (input n (live x))).norm.const_mul (actionBound n)
    rw [sub_self,norm_zero,mul_zero] at l
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun _ => action_norm _ _ _ _) l)
  have a := ((speed_difference n (t x) k r).tendsto (x.val-1)).comp
    ((continuous_subtype_val.tendsto x).sub_const 1)
  have m := ((b ρ).sub (b κ)).const_smul (1/2:ℝ)
  rw [sub_self,smul_zero] at m
  have c := m.add a
  rw [zero_add] at c
  exact c.congr fun y => (sub_eq_iff_eq_add.mp (move_input n (y.val-1) (t x) (t y) k r)).symm

theorem moving_limit (x : Axis) (n : ℕ) (σ : Law n) :
    Tendsto (fun y => (moving x y n).adjoint σ) (𝓝 x)
      (𝓝 (lawAction n (x.val-1) (live x) σ)) := by
  let A := (data (x.val-1) (live x)).transport n
  have p : 0 ≤ actionBound n := by rw [← action_cost n (x.val-1) (live x)]; exact A.pos.le
  have h (y : Axis) (v : Samples n) : ‖(moving x y n).raw v‖ ≤ actionBound n * ‖v‖ := by
    apply (BoundedContinuousFunction.norm_le (mul_nonneg p (norm_nonneg _))).mpr
    intro f
    change ‖(moving x y n).M * v ((moving x y n).normed f)‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (moving x y n).pos.le,
      show (moving x y n).M = actionBound n from action_cost _ _ _]
    exact mul_le_mul_of_nonneg_left (v.norm_coe_le_norm _) p
  have q (u : ℝ) : Tendsto (fun y => (moving x y n).raw (sample n u)) (𝓝 x)
      (𝓝 (A.raw (sample n u))) :=
    Metric.tendsto_nhds.mpr fun ε e => Metric.tendsto_nhds.mp (change_at_point x n u) ε e
  have l := strong_of_points (fun y => (moving x y n).raw) A.raw p h q σ
  exact Metric.tendsto_nhds.mpr fun ε e => Metric.tendsto_nhds.mp l ε e

end SparseLaw.Slope.LogInsert.Cubic

end
