module

public import SparseLaw.Flow.DuplicateGap
public import SparseLaw.Flow.TriangleMean
public import SparseLaw.Flow.Corner
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Exclusion of a persistent edge gap

The trials are ordinary solutions at a fixed second price and the same
regularizer. A bounded expected comparison to them suffices. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
noncomputable section
namespace SparseLaw.Flow
open Stationary Stationary.Tree

private lemma force_mean {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Set Ω} {f g h : Ω → ℝ} {ε K : ℝ} (he : 0 < ε) (hk : 0 < K)
    (ms : MeasurableSet s) (i : Integrable f μ) (j : Integrable g μ) (k : Integrable h μ)
    (H : ∀ᵐ w ∂μ, 0 ≤ f w ∧ 0 ≤ g w ∧ 0 ≤ h w ∧ (w ∈ s → g w ≤ K → h w ≤ K → ε ≤ f w)) :
    μ.real s ≤ (∫ w, f w ∂μ)/ε + ((∫ w, g w ∂μ)+(∫ w, h w ∂μ))/K := by
  rw [← integral_indicator_one ms, ← integral_div, ← integral_add j k, ← integral_div,
    ← integral_add (i.div_const ε) (show Integrable (fun w => (g w+h w)/K) μ from (j.add k).div_const K)]
  refine integral_mono_ae ((integrable_const _).indicator ms)
    ((i.div_const _).add ((j.add k).div_const _)) ?_
  filter_upwards [H] with w ⟨a,b,c,e⟩
  have A := div_nonneg a he.le
  have B := div_nonneg (add_nonneg b c) hk.le
  by_cases hw : w ∈ s
  · rw [indicator_of_mem hw,Pi.one_apply]
    by_cases L : K ≤ g w + h w
    · exact le_add_of_nonneg_of_le A ((one_le_div hk).mpr L)
    exact le_add_of_le_of_nonneg ((one_le_div he).mpr (e hw (by linarith) (by linarith))) B
  rw [indicator_of_notMem hw]; exact add_nonneg A B

variable {d : ℝ≥0} {q r t η δ l u b B : ℝ} {x : Env → ℝ}

private lemma all_children (S : Solution d q η x) :
    ∀ᵐ w ∂roots d, (∀ i, 0 ≤ x (w.1.2 i)) ∧ 0 ≤ x (w.2.2 0) := by
  have h : ∀ᵐ z ∂lists d, ∀ i, 0 ≤ x (z i) := ae_all_iff.mpr fun i =>
    (show MeasurePreserving (fun z : ℕ → Env => z i) (lists d) (poisson d) from
      ⟨measurable_pi_apply i, infinitePi_eval _ i⟩).quasiMeasurePreserving.ae S.nn
  have k : ∀ᵐ s ∂sides d, ∀ i, 0 ≤ x (s.2 i) := Measure.quasiMeasurePreserving_snd.ae h
  exact (Measure.quasiMeasurePreserving_fst.ae k).and
    (Measure.quasiMeasurePreserving_snd.ae (k.mono fun _ h => h 0))

def badPair (d : ℝ≥0) (q r t η δ b B : ℝ) :=
  gapSet d η δ b B (stationary d q η) (stationary d r η) (stationary d t η)

theorem badPair_bound (hd : 0 < (d:ℝ)) (hl : 0 < l) (hu : 0 < u) (ht : 0 < t)
    (hδ : 0 < δ) (hb : 0 < b) (hB : 0 < B) {K : ℝ} (hK : 0 < K) :
    ∃ ε > 0, ∀ q r η, l ≤ q → q ≤ u → 0 < r → r ≤ q → 0 < η → η ≤ 1 → d*η^2 ≤ δ/4 →
      (poissonMeasure d).real {1} * ((poissonMeasure d).real {2} *
        (edges d).real (badPair d q r t η δ b B) ^ 2) ≤
      |log q-log r|/ε + (|log q-log t| + |log r-log t|)/K := by
  let M := t+(1+(B+B)/d)*(1+B/d)
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨ε,hε,H⟩ := triangle_uniform (diagGap_pos hd hl hu hδ)
    (show 0 < min (t/M) (b/d/M*b/d) by positivity) hK
  refine ⟨ε,hε,?_⟩
  intro q r η hq huq hr hrq he he1 he2
  have pq := hl.trans_le hq
  have A := stationary_solution hd pq he
  have C := stationary_solution hd hr he
  have T := stationary_solution hd ht he
  have m : MeasurableSet (badPair d q r t η δ b B) := gapSet_meas A.meas C.meas T.meas
  obtain ⟨i,I⟩ := comparison_mean A C (log_int hd pq he) (log_int hd hr he)
  obtain ⟨j,J⟩ := comparison_mean A T (log_int hd pq he) (log_int hd ht he)
  obtain ⟨k,L⟩ := comparison_mean C T (log_int hd hr he) (log_int hd ht he)
  refine (twice_lower m d).trans (le_trans (force_mean hε hK (twice_meas m) i j k ?_)
    (add_le_add (div_le_div_of_nonneg_right I hε.le)
      (div_le_div_of_nonneg_right (add_le_add J L) hK.le)))
  filter_upwards [comparison_lower A C he,comparison_lower A T he,comparison_lower C T he,
    duplicate_trial (x := stationary d q η) (y := stationary d r η) (δ := δ) T he he1 hb hB,
    all_children A,all_children C] with w X Y Z U a c
  refine ⟨X.1,Y.1,Z.1,?_⟩
  intro hw y z
  have n := hw.1
  obtain ⟨p1,p2,p3⟩ := U hw
  exact (H _ _ _ (X.2 n).1 (X.2 n).2.1 (Y.2 n).2.1 p1 p2 p3
    ((Y.2 n).2.2.trans y) ((Z.2 n).2.2.trans z)
    (duplicate_gap hd hl hq huq hr hrq hδ he he2 hw a.1 a.2 c.1 c.2)).trans (X.2 n).2.2

end SparseLaw.Flow
