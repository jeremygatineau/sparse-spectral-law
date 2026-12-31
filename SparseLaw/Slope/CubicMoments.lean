module

public import SparseLaw.Slope.CriticalUniform
public import SparseLaw.Slope.CriticalLogs

@[expose] public section


/-! # Carrying the two limits of truncated powers to the cubic law

The truncated functions are bounded and continuous in the log variable
at every fixed truncation. This gives the same moment constant on the
critical face, without a uniform integrability assumption.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Slightly LogInsert LogInsert.Power

variable {x r K : ℝ} {y : ℕ → RealLaw} {z : RealLaw}

lemma BoundedPower.limit (e : r ≠ 0) (h : ∀ᵐ u ∂z.law, 0 < u) (j : ∀ n, ∀ᵐ u ∂(y n).law, 0 < u)
    (L : Tendsto (fun n => logLaw (y n)) atTop (𝓝 (logLaw z)))
    (H : ∀ᶠ n in atTop, BoundedPower (y n) r K) : BoundedPower z r K := by
  have s : Split 1 z z := ⟨one_pos,le_rfl,h,by simp⟩
  apply s.power e
  intro M m
  let g := fun u : ℝ => min ((exp u)^r) M
  have c : Continuous g := by
    unfold g
    exact (continuous_exp.rpow_const (fun _ => Or.inl (exp_pos _).ne')).min continuous_const
  let f := C1.bounded g c M (fun u => by
    rw [Real.norm_of_nonneg (le_min (Real.rpow_nonneg (exp_pos _).le _) m)]
    exact min_le_right _ _)
  have E {a : RealLaw} (w : ∀ᵐ u ∂a.law, 0 < u) :
      (∫ u, f u ∂(logLaw a : Measure ℝ)) = ∫ u, T 1 r M u ∂a.law := by
    change (∫ u, f u ∂a.law.map log) = _
    rw [integral_map measurable_log.aemeasurable f.continuous.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [w] with u a
    change min ((exp (log u))^r) M = _
    rw [exp_log a,T,div_one]
  rw [one_mul,← E h]
  refine le_of_tendsto (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp L f) ?_
  filter_upwards [H] with n Hn
  rw [E (j n)]
  exact (integral_mono (Power.int ((j n).mono fun _ w => w.le) one_pos r m) Hn.1
    (fun u => by rw [T,div_one]; exact min_le_left _ _)).trans Hn.2

theorem critical_with_face {S : Set ℝ} (C : IsCompact S) (h : S ⊆ Ioi (0:ℝ))
    (p : r ∈ Ioc (0:ℝ) 1) (a : ∀ x ∈ S, r*|x-1| < 1) :
    ∃ δ > (0:ℝ), ∃ K > (0:ℝ),
      (∀ d : ℝ≥0, ∀ hd : 1 < (d:ℝ), ∀ q : Price,
        (d:ℝ)-1 < δ → (1-(q:ℝ))/((d:ℝ)-1) ∈ S → twoPowers (liveLaw hd q) r K) ∧
      ∀ x, ∀ hx : x ∈ S, twoPowers (cubicLaw (h hx)) r K := by
  obtain ⟨δ,d,B,b,U⟩ := critical_uniform C h p a
  refine ⟨δ,d,B,b,U,fun x hx => ?_⟩
  obtain ⟨P,E⟩ := Critical.exists_path (h hx)
  have D : ∀ᶠ n in atTop, twoPowers (P.z n) r B := by
    filter_upwards [P.eps_limit.eventually (gt_mem_nhds d)] with n hn
    exact U _ (P.hd n) _ hn ((E n).symm ▸ hx)
  have T := cubic_pos (h hx)
  have R n := (P.split n).active
  exact ⟨BoundedPower.limit p.1.ne' T R P.live_logs (D.mono fun _ w => w.1),
    BoundedPower.limit (neg_ne_zero.mpr p.1.ne') T R P.live_logs (D.mono fun _ w => w.2)⟩

end SparseLaw.Slope.Survival
