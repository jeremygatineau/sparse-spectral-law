module

public import SparseLaw.Slope.InteriorC1
public import SparseLaw.Slope.SelectedRadial
public import SparseLaw.Slope.Window

@[expose] public section


/-! # Positive continuous density on the whole punctured disk

The physical stationary law is selected jointly as price and width
approach the interior boundary. The spectral input identifies its
radial observable. The signed inverse gives a continuous derivative
and the positive-width comparison makes it strictly positive.
-/
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff
noncomputable section
namespace SparseLaw.Slope
open SpectralEdge MatrixEdge PlanarEdge
variable {d : ℝ≥0} {μ : Measure ℂ} [IsProbabilityMeasure μ]
  (hd : 1 < (d:ℝ)) (hw : ModelEdge.Weak d μ)
include hd hw

namespace Survival
open PoissonLaw Stationary Stationary.Tree LogInsert.Segment

theorem matches_radial : Matches hd (MatrixEdge.radial d μ) := by
  intro x
  let v := fun n : ℕ => 1/((n:ℝ)+1)
  have p n : 0 < v n := by unfold v; positivity
  obtain ⟨a,φ,s,z,b,o,hφ,M,F,H,R⟩ :=
    selected_radial hd hw x.2 p tendsto_one_div_add_atTop_nhds_zero_nat
  have e : a = law hd x := by
    have T := ((spec hd x).2.comp (approach x)).comp hφ.tendsto_atTop
    have L : pm a = pm (law hd x) :=
      tendsto_nhds_unique M (T.congr fun n =>
        Subtype.ext (field_eq (zero_lt_one.trans hd) (show ((x:ℝ),v (φ n)) ∈ quadrant from ⟨x.2.1,p _⟩)))
    have eq {u v : RealLaw} (h : pm u = pm v) : u = v := by
      have j : u.law = v.law := congrArg (fun m : ProbabilityMeasure ℝ => (m : Measure ℝ)) h
      cases u; cases v; simp_all only
    exact eq L
  rw [← H.mass] at R
  rw [← e]
  have j : radial x (mixture d 0 a) = 1 - meanRead d a x := by
    unfold radial meanRead
    rw [← show (∫ _z, (1:ℝ) ∂inputPair d 0 a) = 1 by simp,← integral_sub (integrable_const _)
      (read_int _ _ x.2.1)]
    apply integral_congr_ae
    have h := input_nn d le_rfl F.nonneg
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,Measure.quasiMeasurePreserving_snd.ae h]
      with v i k
    have l := mul_nonneg i k
    have m := add_pos_of_pos_of_nonneg x.2.1 l
    rw [mass,LogInsert.Segment.read,max_eq_right l]
    field_simp
    ring
  exact sub_right_injective (R.trans j)

end Survival

theorem interior_density :
    ContDiffOn ℝ 1 (radial d μ) (Ioo (0:ℝ) 1) ∧
    (∀ q ∈ Ioo (0:ℝ) 1, HasDerivAt (radial d μ) (deriv (radial d μ) q) q ∧
      0 < deriv (radial d μ) q) ∧
    ContinuousOn (deriv (radial d μ)) (Ioo (0:ℝ) 1) ∧
    normalized d μ = ENNReal.ofReal (radial d μ 0) • Measure.dirac (0:ℂ) +
      (volume.restrict {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}).withDensity
        (fun z => ENNReal.ofReal (deriv (radial d μ) (‖z‖^2) / Real.pi)) := by
  have H := Survival.matches_radial hd hw
  have D (q : ℝ) (h : q ∈ Ioo (0:ℝ) 1) : HasDerivAt (radial d μ) (deriv (radial d μ) q) q := by
    obtain ⟨k,_,L⟩ := Survival.derivative hd ⟨q,h⟩ H
    exact L.differentiableAt.hasDerivAt
  have P (q : ℝ) (h : q ∈ Ioo (0:ℝ) 1) :=
    interior_positive (μ := fun _ => μ) hd hw h (D q h)
  exact ⟨Survival.radial_c1 hd H,fun q h => ⟨D q h,P q h⟩,
    Survival.derivative_cont hd H,planar_with_atom hd hw D P⟩

end SparseLaw.Slope
