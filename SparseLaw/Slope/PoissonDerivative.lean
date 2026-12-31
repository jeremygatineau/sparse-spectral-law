module

public import SparseLaw.Slope.PoissonRemainder

@[expose] public section


/-! # Actual right derivative on every positive Poisson segment

The bound is simultaneous in all ranks. The coefficient of the
sum of first absolute log moments is less than 2d² and tends to
4/3 at the critical face.
-/
open MeasureTheory Set Real Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival.SegmentInput
open PoissonLaw LogInsert Segment Slightly
variable (S : SegmentInput)

def updateAlong (n : ℕ) (t : ℝ) :=
  if h : t ∈ Icc (0:ℝ) 1 then centredLaw n (S.part ⟨t,h⟩).later.update
  else centredLaw n S.lists.update

theorem derivative (h : Integrable log S.a.law) (j : Integrable log S.b.law) (n : ℕ) :
    HasDerivWithinAt (S.updateAlong n) (S.D n) (Icc (0:ℝ) 1) 0 := by
  have l (t : ℝ) (p : t ∈ Icc (0:ℝ) 1) :
      ‖S.updateAlong n t - centredLaw n S.lists.update - t • S.D n‖ ≤ S.size*t^2 := by
    rw [updateAlong,dite_eq_left p]
    exact S.remainder ⟨t,p⟩ h j n
  have e := l 0 ⟨le_rfl,zero_le_one⟩
  simp only [zero_smul,sub_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    mul_zero,norm_le_zero_iff,sub_eq_zero] at e
  rw [hasDerivWithinAt_iff_tendsto]
  have v : Tendsto (fun t => S.size*t) (𝓝[Icc (0:ℝ) 1] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun t : ℝ => S.size*t) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Icc (0:ℝ) 1))
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ v
  filter_upwards [self_mem_nhdsWithin] with t p
  rw [sub_zero,e,Real.norm_of_nonneg p.1]
  rcases p.1.eq_or_lt with u|u
  · simp [← u]
  exact (mul_le_mul_of_nonneg_left (l t p) (inv_pos.mpr u).le).trans_eq (by field_simp)

theorem global_cost : S.deletionCost < 2*(S.d:ℝ)^2 := by
  let L := S.lists
  have e := (extinction_margin L.hd L.hs L.surv).1
  have a : 0 < 1-L.s := L.chi ▸ exp_pos _
  have v : L.s < 1-L.r := by
    unfold Lists.r skipProb
    linarith only [mul_lt_mul_of_pos_right e a]
  rw [deletionCost,div_lt_iff₀ (sub_pos.mpr L.lt)]
  exact mul_lt_mul_of_pos_left v (mul_pos (by norm_num) (pow_pos L.dp 2))

theorem cost_limit {x : ℝ} (p : 0 < x) {U : ℕ → SegmentInput}
    (h : Tendsto (fun n => (U n).point) atTop (𝓝 (centre p))) :
    Tendsto (fun n => (U n).deletionCost) atTop (𝓝 (4/3)) := by
  let P : Critical x :=
    ⟨fun n => (U n).d,fun n => (U n).p,fun n => (U n).hd,h.fst_nhds.fst_nhds,p,h.fst_nhds.snd_nhds⟩
  have l := ((P.degree.const_mul 2).mul P.scaled)
  norm_num at l
  refine l.congr fun n => ?_
  change 2*(U n).d*(((U n).d:ℝ)/(1-(U n).lists.r)*(U n).lists.s) = _
  unfold deletionCost
  ring

end SparseLaw.Slope.Survival.SegmentInput
