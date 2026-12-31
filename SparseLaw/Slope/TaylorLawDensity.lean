module

public import SparseLaw.Slope.TaylorLawPositive
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section


/-! # Smooth positive planar density on the entire punctured open disk

Only the spectral law at the stated degree is used. The neighbouring
degree estimates concern the tree inverse alone. -/
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace SparseLaw.Slope
open SpectralEdge MatrixEdge PlanarEdge Slightly LogInsert LogInsert.Nodes Survival
variable {d : ℝ≥0} {μ : Measure ℂ} [IsProbabilityMeasure μ]
  (hd : 1 < (d:ℝ)) (hw : ModelEdge.Weak d μ)
include hd hw

theorem single_inward_smooth :
    ContDiffOn ℝ ∞ (fun x => radialWindow (fun _ => μ) (d,x))
      {x | 0 < x ∧ ((d:ℝ)-1)*x < 1} := by
  rw [contDiffOn_infty]
  intro r x p
  let w : PositiveWindow := ⟨(d,x),hd.le,p⟩
  obtain ⟨δ,D,B,q,K,b,k,e⟩ := region w
  obtain ⟨W,l⟩ := e d hd (by change |(d:ℝ)-d| < δ; simpa)
  have h : ModelEdge.Weak W.d μ := by rw [show W.d = d from NNReal.eq l]; exact hw
  obtain ⟨a,g⟩ := all_changes W.L _ B q W.b W.p W.interior
  have u := (W.data (μ := fun _ => μ) h r (fun i _ => a (2*i)) (g _)).derivatives
    (fun _ => Lists.lawCap_nn _ _ _ _) (fun _ => (k _).le) (Lists.radialCap_nn _ _ _)
    (convex_ball _ _) isOpen_ball
  rw [l] at u
  exact (u.1.contDiffAt (ball_mem_nhds x b)).contDiffWithinAt

theorem single_radial_smooth : ContDiffOn ℝ ∞ (radial d μ) (Ioo (0:ℝ) 1) := by
  have p := sub_pos.mpr hd
  have t : MapsTo (distIn d) (Ioo (0:ℝ) 1) {x | 0 < x ∧ ((d:ℝ)-1)*x < 1} := by
    intro x h
    refine ⟨div_pos (sub_pos.mpr h.2) p,?_⟩
    rw [distIn,mul_div_cancel₀ _ p.ne']
    exact sub_lt_self _ h.1
  have e := (single_inward_smooth hd hw).comp
    (show ContDiffOn ℝ ∞ (distIn d) (Ioo (0:ℝ) 1) by unfold distIn; fun_prop) t
  refine (contDiffOn_const (c := (1:ℝ)) |>.sub
    ((contDiffOn_const (c := ((d:ℝ)-1)^2)).mul e)).congr ?_
  intro x _
  simp only [Function.comp_apply,radialWindow,hd.ne',ite_false,
    Real.toNNReal_coe,distIn,mul_div_cancel₀ _ p.ne',sub_sub_cancel,mul_div_cancel₀ _ (pow_ne_zero 2 p.ne')]

theorem smooth_density :
    ContDiffOn ℝ ∞ (radial d μ) (Ioo (0:ℝ) 1) ∧
    ContDiffOn ℝ ∞ (deriv (radial d μ)) (Ioo (0:ℝ) 1) ∧
    (∀ q ∈ Ioo (0:ℝ) 1, 0 < deriv (radial d μ) q) ∧
    ContDiffOn ℝ ∞ (fun z : ℂ => deriv (radial d μ) (‖z‖^2) / Real.pi)
      {z | 0 < ‖z‖ ∧ ‖z‖ < 1} ∧
    (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → 0 < deriv (radial d μ) (‖z‖^2) / Real.pi) ∧
    normalized d μ = ENNReal.ofReal (radial d μ 0) • Measure.dirac (0:ℂ) +
      (volume.restrict {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}).withDensity
        (fun z => ENNReal.ofReal (deriv (radial d μ) (‖z‖^2) / Real.pi)) := by
  obtain ⟨_,p,_,e⟩ := interior_density hd hw
  have s := single_radial_smooth hd hw
  have t := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mp s |>.2
  have m : MapsTo (fun z : ℂ => ‖z‖^2) {z | 0 < ‖z‖ ∧ ‖z‖ < 1} (Ioo (0:ℝ) 1) :=
    fun z h => ⟨pow_pos h.1 _,pow_lt_one₀ (norm_nonneg _) h.2 (by decide)⟩
  exact ⟨s,t,fun q h => (p q h).2,(t.comp (contDiff_norm_sq ℝ).contDiffOn m).div_const _,
    fun z a b => div_pos (p _ (m (show z ∈ _ from ⟨a,b⟩))).2 Real.pi_pos,e⟩

end SparseLaw.Slope
