module

public import SparseLaw.Slope.CornerScale

@[expose] public section


/-! # Uniform conditional moments up to and including the critical degree limit -/
open MeasureTheory Set Real Finset
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner.Trial
open PoissonLaw

variable {d : ℝ≥0} {D : ℝ} (T : Trial d D)
lemma un : ∀ᵐ z ∂T.U.law, 0 ≤ z := input_nn d le_rfl T.normalized.1

lemma positive_pair : ∀ᵐ z ∂T.U.law.prod T.U.law, 0 ≤ z.1 ∧ 0 ≤ z.2 :=
  (Measure.quasiMeasurePreserving_fst.ae T.un).and (Measure.quasiMeasurePreserving_snd.ae T.un)

lemma raw_bound (k : ℕ) :
    moment T.X k ≤ moment T.U k / (T.q:ℝ)^k := by
  have p := T.qp
  have q : 0 ≤ T.δ := sq_nonneg _
  have m := (measurable_update (T.q:ℝ) T.δ)
  have i := T.xm k
  rw [← T.normalized.2,integrable_map_measure (by fun_prop) m.aemeasurable] at i
  have j := (T.um k).comp_snd T.U.law
  have e : (∫ w, w.2^k ∂T.U.law.prod T.U.law) = moment T.U k := by
    rw [integral_prod_symm _ j]
    simp [moment]
  rw [moment,← T.normalized.2,integral_map m.aemeasurable (by fun_prop),← e,← integral_div]
  refine integral_mono_ae i (j.div_const _) ?_
  filter_upwards [T.positive_pair] with z hz
  obtain ⟨a,b⟩ := hz
  change (z.2 / ((T.q:ℝ)+T.δ*z.1*z.2))^k ≤ z.2^k/(T.q:ℝ)^k
  rw [← div_pow]
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left b p (le_add_of_nonneg_right (by positivity))) k

lemma live_bound {k : ℕ} (l : k ≠ 0) :
    moment T.Z k ≤ moment T.V k / (T.q:ℝ)^k := by
  have e := T.raw_bound k
  rw [split_moment T.xp T.xm l,split_moment T.up T.um l,mul_div_assoc] at e
  exact (mul_le_mul_iff_right₀ (sp T.hd)).mp e

theorem live_recurrence (k : ℕ) :
    moment T.V (k+1) =
      s d * (∑ i ∈ range k, (k.choose i : ℝ)/d^i *
        (moment T.Z (i+1)*moment T.V (k-i))) + moment T.Z (k+1)/d^k := by
  have a : moment T.U (k+1) =
      (∑ i ∈ range k, (k.choose i : ℝ)/d^i *
        (moment T.X (i+1)*moment T.U (k-i))) + moment T.X (k+1)/d^k :=
    recurrence T.dp T.xm k
  rw [split_moment T.up T.um (Nat.succ_ne_zero _),split_moment T.xp T.xm
    (Nat.succ_ne_zero _)] at a
  apply mul_left_cancel₀ (sp T.hd).ne'
  rw [a,mul_add,mul_div_assoc,← mul_assoc,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have v : i < k := mem_range.mp hi
  rw [split_moment T.xp T.xm (Nat.succ_ne_zero _),split_moment T.up T.um (by omega)]
  ring

lemma absorb {k : ℕ} (h : 1 ≤ k) {B : ℝ}
    (b : (∑ i ∈ range k, (k.choose i : ℝ)/d^i *
        (moment T.Z (i+1)*moment T.V (k-i))) ≤ B) : moment T.V (k+1) ≤ 4*D*B := by
  have i := T.live_bound (Nat.succ_ne_zero k)
  have p := T.dp
  have g := T.Dp
  have q := sp T.hd
  have a := nn (T.up.active.mono fun _ h => h.le) (k+1)
  have u : moment T.Z (k+1)/(d:ℝ)^k ≤ moment T.V (k+1)*(1-s d/(4*D)) := by
    refine (div_le_div_of_nonneg_right i (by positivity : 0 ≤ (d:ℝ)^k)).trans ?_
    exact (show moment T.V (k+1)/(T.q:ℝ)^(k+1)/(d:ℝ)^k =
      moment T.V (k+1)*(1/((d:ℝ)^k*(T.q:ℝ)^(k+1))) by ring).trans_le
      (mul_le_mul_of_nonneg_left (T.power_gap k h) a)
  have j : moment T.V (k+1)*(s d/(4*D)) ≤ s d*B := by
    linarith only [T.live_recurrence k,u,mul_le_mul_of_nonneg_left b q.le]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at j
  apply (mul_le_mul_iff_left₀ q).mp
  linarith only [j]

theorem uniform (D : ℝ) (k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {d : ℝ≥0} (T : Trial d D),
      moment T.V k ≤ M ∧ moment T.Z k ≤ M := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _|k
    · exact ⟨1,le_rfl,fun T => by simp [zero]⟩
    rcases k.eq_zero_or_pos with rfl|p
    · exact ⟨1,le_rfl,fun T => ⟨T.input_unit.le,T.unit.le⟩⟩
    have r (i : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ {d : ℝ≥0} (T : Trial d D), i < k+1 →
        moment T.V i ≤ M ∧ moment T.Z i ≤ M := by
      by_cases a : i < k+1
      · obtain ⟨M,l,h⟩ := ih i a
        exact ⟨M,l,fun T _ => h T⟩
      · exact ⟨1,le_rfl,fun _ m => (a m).elim⟩
    choose M m h using r
    let B := ∑ i ∈ range k, (k.choose i : ℝ) * (M (i+1)*M (k-i))
    let A := max 1 (4*D*B)
    refine ⟨max A (A/((1:ℝ)/2)^(k+1)), (le_max_left _ _).trans (le_max_left _ _),?_⟩
    intro d T
    have e : moment T.V (k+1) ≤ A := by
      apply le_max_of_le_right
      apply T.absorb p
      apply Finset.sum_le_sum
      intro i hi
      have l : i < k := mem_range.mp hi
      have j := nn (T.up.active.mono fun _ h => h.le) (k-i)
      have w := nn (T.xp.active.mono fun _ h => h.le) (i+1)
      exact mul_le_mul (div_le_self (by positivity) (one_le_pow₀ T.hd.le))
        (mul_le_mul (h (i+1) T (by omega)).2 (h (k-i) T (by omega)).1 j
          (zero_le_one.trans (m _))) (mul_nonneg w j) (by positivity)
    exact ⟨e.trans (le_max_left _ _),(T.live_bound (Nat.succ_ne_zero k)).trans
      ((div_le_div₀ (zero_le_one.trans (le_max_left _ _)) e (by positivity)
        (pow_le_pow_left₀ (by norm_num) T.half _)).trans (le_max_right _ _))⟩

end SparseLaw.Slope.Survival.Corner.Trial
