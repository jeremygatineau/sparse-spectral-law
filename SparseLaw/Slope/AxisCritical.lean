module

public import SparseLaw.Slope.PoissonNeighbourhood

@[expose] public section


/-! # Uniform endpoint and squared-weight estimates through degree one -/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert
open Skipped Lists Slightly

lemma Skipped.Perturb.readings {P Q : Skipped} {e : ℝ} (h : P.Perturb Q e) :
    Compared P Q (5*e) := by
  constructor
  intro A B k
  exact (h.evaluate k).trans (by nlinarith only [mul_le_mul_of_nonneg_right k.le h.pos])

namespace Cubic
variable {a : ℝ} {ν : Measure ℝ≥0∞} [IsProbabilityMeasure ν]

/-- Both weights stay at their base values throughout the neighbourhood. -/
def Weighted (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] (x y b θ : ℝ) (Q : Skipped) : Prop :=
  (∀ u ∉ Icc x y, Q.branch.K Cubic.gauge u ≤ Cubic.gauge u - (1-(2/3:ℝ))/2 ∧
    Q.branch.K Cubic.gauge u ≤ θ*Cubic.gauge u) ∧
  ∀ u, Q.branch.J ((weight ν) + b • Cubic.gauge : Test) u ≤ θ*((weight ν) + b • Cubic.gauge : Test) u

theorem weighted_readings (f : Fixed a ν) :
    ∃ x y : ℝ, x ≤ y ∧ ∃ b > (0:ℝ), ∃ θ < (1:ℝ), ∃ ε > (0:ℝ),
      ∀ Q, Compared Q (data a ν) ε → Weighted ν x y b θ Q := by
  let g := 1-(2/3:ℝ)
  have p : 0 < g := sub_pos.mpr (axes f).small
  obtain ⟨D,w,da,x,y,i⟩ := (axes f).drift_gap (δ := 3*g/4) (by positivity)
    (by change 3*g/4 < g; linarith) (show (2:ℝ) = (4/3-2/3)/(1-2/3) by norm_num)
  have m : x ≤ y := nonempty_Icc.mp (i ▸ D.ne)
  obtain ⟨A,b,r,j⟩ := (data a ν).branch.loss_weight D (harmonic f)
  have e : D.W = Cubic.gauge := w
  rw [e] at j
  change A.w = (weight ν) + b • Cubic.gauge at j
  let K := (5:ℝ)
  let T := 3+4*b
  have k : 0 < K := by norm_num [K]
  have t : 0 < T := by unfold T; positivity
  have u : Bounded K Cubic.gauge := by
    rw [show K = 1+2*2 by norm_num [K]]
    exact Lists.gauge_estimate (by norm_num : (0:ℝ) ≤ 2)
  have v : Bounded T A.w := j.symm ▸ bounded_weight r
  have l := A.dp
  let δ := min (g/2/K) (A.δ/2/T)
  let ε := min (g/4/(28*K)) (A.δ/2/(28*T))
  have dp : 0 < δ := by unfold δ; positivity
  refine ⟨x,y,m,b,r,1-δ,sub_lt_self _ dp,ε,by unfold ε; positivity,fun Q z => ⟨?_,?_⟩⟩
  · intro s o
    have loss := D.loss s (by rwa [i])
    rw [e,da] at loss
    have c := (abs_le.mp (z.positive u s)).2
    have d : 28*K*ε ≤ g/4 := (le_div_iff₀' (by positivity : 0 < 28*K)).mp (min_le_left _ _)
    have n : δ*Cubic.gauge s ≤ g/2 := (mul_le_mul_of_nonneg_left
      (le_of_abs_le (u.bound s)) dp.le).trans ((le_div_iff₀ k).mp (min_le_left _ _))
    change _ ≤ Cubic.gauge s-g/2 ∧ _
    constructor <;> linarith only [loss,c,d,n]
  intro s
  rw [← j]
  have c := (abs_le.mp (z.compare v true s)).2
  rw [observe_J,observe_J] at c
  have d : 28*T*ε ≤ A.δ/2 := (le_div_iff₀' (by positivity : 0 < 28*T)).mp (min_le_right _ _)
  have n : δ*A.w s ≤ A.δ/2 := (mul_le_mul_of_nonneg_left
    (le_of_abs_le (v.bound s)) dp.le).trans ((le_div_iff₀ t).mp (min_le_right _ _))
  linarith only [A.loss s,c,d,n]

end Cubic
end SparseLaw.Slope.LogInsert
