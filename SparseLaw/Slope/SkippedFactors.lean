module

public import SparseLaw.Slope.CoefficientPowers
public import SparseLaw.Slope.PowerBootstrap

@[expose] public section


/-! # The two factors of each signed insertion branch -/
open MeasureTheory Set Filter Topology Real
noncomputable section
namespace SparseLaw.Slope.LogInsert.Skipped

variable (P : Skipped) {z : Residual}

def sameFactors (s : 0 ≤ z.1.1) (v : 0 ≤ z.1.2) : Factors where
  σ u := P.c u z
  h u := 1-P.c u z-P.b u z
  g u := P.b u z
  hn u := by linarith only [(P.range u s v).2.2]
  gn u := (P.range u s v).2.1
  gap u := by rw [abs_of_nonneg (P.range u s v).1]; ring
  ds u := by
    refine (coefficient_derivatives P.dp P.qp s v u).1.congr_deriv ?_
    unfold c b
    ring
  dh u := by
    obtain ⟨i,j⟩ := coefficient_derivatives P.dp P.qp s v u
    refine ((i.const_sub 1).sub j).congr_deriv ?_
    unfold c b
    ring
  dg u := (coefficient_derivatives P.dp P.qp s v u).2

def oppositeFactors (s : 0 ≤ z.1.1) (v : 0 ≤ z.1.2) : Factors where
  σ u := -P.b u z
  h u := 1-P.b u z
  g _ := 0
  hn u := by
    obtain ⟨i,_,j⟩ := P.range u s v
    linarith
  gn _ := le_rfl
  gap u := by rw [abs_neg,abs_of_nonneg (P.range u s v).2.1,add_zero]
  ds u := by
    refine (coefficient_derivatives P.dp P.qp s v u).2.neg.congr_deriv ?_
    unfold b
    ring
  dh u := by
    refine ((coefficient_derivatives P.dp P.qp s v u).2.const_sub 1).congr_deriv ?_
    unfold b
    ring
  dg u := by simpa using hasDerivAt_const u (0:ℝ)

theorem powers (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ P : Skipped, P.branch.Powers n B := by
  obtain ⟨B,p,h⟩ := Factors.uniform n 0 0 0 le_rfl
  refine ⟨B,p,fun P => ⟨p,fun j _ => ?_⟩⟩
  apply P.tagged
  intro i
  filter_upwards [P.valid] with z t
  have w (F : Factors) : SmoothBound n (fun u => F.σ u ^ j) B := by
    have e : F.term j 0 0 0 = fun u => F.σ u ^ j := by funext u; simp [Factors.term]
    rw [← e]
    exact h F j
  cases i
  · exact w (P.oppositeFactors t.1 t.2.1)
  · exact w (P.sameFactors t.1 t.2.1)

end SparseLaw.Slope.LogInsert.Skipped
