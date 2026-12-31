module

public import SparseLaw.Flow.FieldBudget
public import SparseLaw.Tree.Extinction

@[expose] public section


/-! # Uniform localization on the common environment

On extinction, the message at any price at least l is bounded by η times
a finite sum over the generations before extinction. On survival we keep
the branching limit in a compact subinterval of the positive half-line. -/
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.Flow
open Stationary Stationary.Tree AmplitudeEdge

variable {d : ℝ≥0} {l q η ε : ℝ}

def prefixBound (d : ℝ≥0) (l : ℝ) : ℕ → Env → ℝ
  | 0 => fun _ => 0
  | n+1 => fun w => branchInput offspring d 1 true (prefixBound d l n) w / l

lemma prefix_meas (n : ℕ) : Measurable (prefixBound d l n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (measurable_branchInput d 1 ih true).div_const _

lemma extinct_bound (hd : 0 < (d:ℝ)) (hl : 0 < l) (hq : l ≤ q) (he : 0 < η) (n : ℕ) :
    ∀ᵐ w ∂poisson d, normalizedGeneration d n w = 0 →
      stationary d q η w ≤ η * prefixBound d l n w := by
  induction n with
  | zero => exact .of_forall fun _ h => (one_ne_zero h).elim
  | succ n ih =>
    have pq := hl.trans_le hq
    filter_upwards [children_ae ih,stationary_eq hd pq he,(inputs_law hd pq he).positive he]
      with w ch E ⟨a,b⟩ h
    rw [nextG] at h
    have G := (side_eq_zero hd (offspring.gen_nonneg hd n) true w).mp h
    rw [E,Inputs.X,prefixBound,← mul_div_assoc]
    apply le_trans (div_le_div_of_nonneg_left b.le hl
      (hq.trans (le_add_of_nonneg_right (mul_pos a b).le)))
    apply div_le_div_of_nonneg_right _ hl.le
    simp only [inputs,branchInput,LogRatio.Tree.avg,mul_add,mul_one,← mul_div_assoc,Finset.mul_sum]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
      ch true i (G i)) hd.le)

private def covered (d : ℝ≥0) (l : ℝ) (k : ℕ) : Set Env :=
  {w | amplitude d w ∈ Icc (1/((k:ℝ)+1)) (k+1) ∨
    ∃ n, normalizedGeneration d n w = 0 ∧ prefixBound d l n w ≤ k+1}

/-- The exceptional set is uniform in the positive regularizer and the price. -/
theorem cover (hd : 1 < (d:ℝ)) (hl : 0 < l) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∃ s : Set Env, MeasurableSet s ∧ (poisson d).real s < ε ∧
      ∀ q η, l ≤ q → 0 < η → ∀ᵐ w ∂poisson d, w ∉ s →
      amplitude d w ∈ Icc (1/K) K ∨ stationary d q η w ≤ η*K := by
  have dp := zero_lt_one.trans hd
  have W := amplitude_limit hd
  have M (k : ℕ) : MeasurableSet (covered d l k) := by
    simp only [covered,ofPred_or,ofPred_exists,ofPred_and]
    exact (W.meas measurableSet_Icc).union (MeasurableSet.iUnion fun n =>
      (measurableSet_eq_fun (measurable_G d n) measurable_const).inter
        (measurableSet_le (prefix_meas n) measurable_const))
  have H : Monotone (covered d l) := by
    intro m n h w hw
    have k : (m:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ h
    rcases hw with ⟨a,b⟩ | ⟨i,g,c⟩
    · exact Or.inl ⟨(one_div_le_one_div_of_le (by positivity) k).trans a,b.trans k⟩
    exact Or.inr ⟨i,g,c.trans k⟩
  have F : ∀ᵐ w ∂poisson d, w ∈ ⋃ k, covered d l k := by
    filter_upwards [W.extinction dp,W.nonneg dp] with w h a
    apply mem_iUnion.mpr
    rcases a.eq_or_lt with z | p
    · obtain ⟨n,e⟩ := h.mp z.symm
      obtain ⟨k,hk⟩ := exists_nat_gt (prefixBound d l n w)
      exact ⟨k,Or.inr ⟨n,e,by linarith⟩⟩
    obtain ⟨k,hk⟩ := exists_nat_gt (max (amplitude d w) (1/amplitude d w))
    obtain ⟨i,j⟩ := max_lt_iff.mp hk
    exact ⟨k,Or.inl ⟨(div_le_iff₀ (by positivity)).mpr (by nlinarith [(div_lt_iff₀ p).mp j]),
      by linarith⟩⟩
  have t := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop H
    (μ := poisson d))
  rw [measure_congr (show (⋃ k, covered d l k) =ᵐ[poisson d] univ from
    ae_eq_univ.mpr F),measure_univ,ENNReal.toReal_one] at t
  obtain ⟨k,hk⟩ := (t.eventually (lt_mem_nhds (show 1-ε < 1 by linarith))).exists
  refine ⟨k+1,by positivity,(covered d l k)ᶜ,(M k).compl,?_,?_⟩
  · rw [probReal_compl_eq_one_sub (M k)]
    change 1-ε < (poisson d).real (covered d l k) at hk
    linarith
  intro q η hq he
  filter_upwards [ae_all_iff.mpr (extinct_bound dp hl hq he)] with w h hw
  rcases not_not.mp hw with a | ⟨i,g,b⟩
  · exact Or.inl a
  exact Or.inr ((h i g).trans (mul_le_mul_of_nonneg_left b he.le))

end SparseLaw.Flow
