module

public import SparseLaw.Slope.CubicInverse

@[expose] public section


/-! # Bijectivity and a priori estimates with the same constant

The lower bound controls every test, giving uniqueness even among
solutions for which no bound was specified in advance.
-/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert

namespace Branch
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] (P : Branch Ω)

def Controlled (C : ℝ) : Prop :=
  ∀ γ ∈ Icc (0:ℝ) 1, Function.Bijective (P.system γ) ∧
    ∀ f : C1, ‖f‖ ≤ C*‖P.system γ f‖

theorem control (D : P.Drift) (T : P.Trivial) (A : P.Loss) (M : ℝ) :
    ∃ η > (0:ℝ), ∀ (Q : Branch Ξ), P.Near A Q M η → Q.Controlled η⁻¹ := by
  obtain ⟨η,p,h⟩ := P.nearby_lower (Ξ := Ξ) D T A M
  refine ⟨η,p,fun Q a γ g => ⟨⟨?_,?_⟩,h Q a γ g⟩⟩
  · intro f k e
    obtain ⟨v,_,uniq⟩ := Base.invert (X := C1) Q.operator (fun r f => Q.system r f)
      (fun _ _ => rfl) (inv_pos.mpr p) (h Q a) γ g (Q.system γ k)
    have l := h Q a γ g f
    rw [e] at l
    exact (uniq f ⟨e,l⟩).trans (uniq k ⟨rfl,h Q a γ g k⟩).symm
  · intro y
    obtain ⟨f,⟨e,_⟩,_⟩ := Base.invert (X := C1) Q.operator (fun r f => Q.system r f)
      (fun _ _ => rfl) (inv_pos.mpr p) (h Q a) γ g y
    exact ⟨f,e⟩

end Branch

namespace Cubic
open Slightly

theorem comparison {a : ℝ} {ν : Measure ℝ≥0∞} [IsProbabilityMeasure ν]
    (F : Fixed a ν) (M : ℝ) :
    ∃ A : (data a ν).branch.Loss, ∃ η > (0:ℝ), ∀ Q : Skipped,
      (data a ν).branch.Near A Q.branch M η → Q.branch.Controlled η⁻¹ := by
  obtain ⟨D⟩ := drift F
  obtain ⟨B⟩ := opposite F
  let P := (data a ν).branch
  obtain ⟨A⟩ := P.loss D (harmonic F)
  obtain ⟨η,p,h⟩ := P.control (Ξ := Bool × Residual) D (P.trivial D (harmonic F) B) A M
  exact ⟨A,η,p,fun Q => h Q.branch⟩

theorem controlled {x : ℝ} (hx : 0 < x) :
    ∃ C > (0:ℝ), (operator hx).Controlled C := by
  let _ := (fix_fixed hx).prob
  let Q := data (x-1) (fix (x-1))
  obtain ⟨A,η,p,h⟩ := comparison (fix_fixed hx) Q.branch.mass
  exact ⟨_,inv_pos.mpr p,h Q ⟨le_rfl, fun u => (A.loss u).trans
    (sub_le_sub_left (half_lt_self A.dp).le _),by simp [p.le,Q]⟩⟩

end Cubic
end SparseLaw.Slope.LogInsert
