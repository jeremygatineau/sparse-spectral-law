module

public import SparseLaw.Slope.CornerMoment

@[expose] public section


/-! # The moment recursion by distinguishing one child -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real Finset
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner
open PoissonLaw Stationary Stationary.Tree AmplitudeEdge EdgeLaw

def moment (a : RealLaw) (k : ℕ) := ∫ x, x^k ∂a.law
lemma zero (a : RealLaw) : moment a 0 = 1 := by simp [moment]
lemma one (a : RealLaw) : moment a 1 = ∫ x, x ∂a.law := by simp [moment]
lemma nn {a : RealLaw} (h : ∀ᵐ x ∂a.law, 0 ≤ x) (k : ℕ) : 0 ≤ moment a k :=
  integral_nonneg_of_ae (h.mono fun _ p => pow_nonneg p k)

variable {d : ℝ≥0} {a : RealLaw} {Y : Env → ℝ}

lemma read (R : Realizes d a Y) (k : ℕ) : (∫ w, Y w ^ k ∂poisson d) = moment a k := by
  unfold moment
  rw [← R.map_eq,integral_map R.aemeasurable (by fun_prop)]

lemma lp_of (R : Realizes d a Y) (h : AllMoments a) (k : ℕ) :
    MemLp Y (k+1 : ℕ) (poisson d) := by
  have l := h.lp (Nat.succ_ne_zero k)
  rw [← R.map_eq] at l
  exact (memLp_map_measure_iff (by fun_prop) R.aemeasurable).mp l

lemma input_moments (hd : 0 < (d:ℝ)) (h : AllMoments a) :
    AllMoments (mixture d 0 a) := by
  obtain ⟨Y,R⟩ := exists_on_tree hd a.law
  have U := Realizes.input (a := a) R 0 true
  intro k
  have i := memLp_side (b := true) hd R.measurable (lp_of (a := a) R h k)
  rw [← U.map_eq,integrable_map_measure (by fun_prop) U.aemeasurable]
  simpa [Function.comp_def] using integrable_pow_of_memLp i (Nat.le_succ k)

theorem recurrence (hd : 0 < (d:ℝ)) (h : AllMoments a) (k : ℕ) :
    moment (mixture d 0 a) (k+1) =
      (∑ i ∈ range k, (k.choose i : ℝ) / d^i *
        (moment a (i+1) * moment (mixture d 0 a) (k-i))) +
      moment a (k+1) / d^k := by
  obtain ⟨Y,R⟩ := exists_on_tree hd a.law
  have U := Realizes.input (a := a) R 0 true
  have V : Realizes d (mixture d 0 a) (side d true Y) := by simpa only [zero_add] using U
  have g := shifted_moment hd R.measurable 0 k (lp_of (a := a) R h k)
  simp only [read (a := a) R,read V,zero_mul,zero_add] at g
  rw [sum_range_succ,Nat.choose_self,Nat.cast_one,Nat.sub_self,zero,mul_one,
    one_div,inv_mul_eq_div] at g
  exact g

lemma input_mean (hd : 0 < (d:ℝ)) (h : AllMoments a) :
    moment (mixture d 0 a) 1 = moment a 1 := by
  simpa using recurrence hd h 0

lemma input_second (hd : 0 < (d:ℝ)) (h : AllMoments a) :
    moment (mixture d 0 a) 2 = moment a 1 ^ 2 + moment a 2 / d := by
  simpa [input_mean hd h,sq] using recurrence hd h 1

end SparseLaw.Slope.Survival.Corner
