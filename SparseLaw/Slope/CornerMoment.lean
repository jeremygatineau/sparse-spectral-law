module

public import SparseLaw.Slope.StarLoss
public import SparseLaw.Slope.SharedFlags
public import SparseLaw.Tree.SignedMoments
public import SparseLaw.Tree.Representation

@[expose] public section


/-! # Finite moments at zero width above the reciprocal degree

At fixed degree first use the positive-width estimate from tightness.
Pass to the weak limit by integration over open superlevel sets.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner
open PoissonLaw Stationary Stationary.Tree AmplitudeEdge

def AllMoments (a : RealLaw) := ∀ k : ℕ, Integrable (fun x => x^k) a.law

lemma AllMoments.lp {a : RealLaw} (h : AllMoments a) {k : ℕ} (p : k ≠ 0) :
    MemLp id (k : ℕ) a.law := by
  apply memLp_of_pow p measurable_id
  simpa only [id_eq,← abs_pow] using (h k).abs

lemma finite {d : ℝ≥0} (hd : 1 < (d:ℝ)) (q : Price) (j : 1/(d:ℝ) < q) :
    AllMoments (law hd q) := by
  intro k
  rcases k.eq_zero_or_pos with rfl|p
  · simp
  have m : 0 < (q:ℝ) := q.2.1
  have d0 := zero_lt_one.trans hd
  obtain ⟨C,_,A⟩ := MessageLaw.moments hd j m (fun _ e => MessageLaw.tight hd m m e) k
  let v := fun n : ℕ => 1/((n:ℝ)+1)
  have h (n : ℕ) : 0 < v n := by unfold v; positivity
  have L := (spec hd q).2.comp (approach q)
  have R := StarBound.lower_integral L (f := fun x => |x|^k) (by fun_prop)
    (fun _ => by positivity) (fun t => isOpen_lt continuous_const (by fun_prop))
  have B : ∀ᶠ n in atTop, (∫⁻ x, ENNReal.ofReal (|x|^k)
      ∂(fieldLaw d0 ((q:ℝ),v n) : Measure ℝ)) ≤ ENNReal.ofReal C := by
    have H : Tendsto v atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,.of_forall h⟩
    filter_upwards [H.eventually A] with n e
    have M := (stationary_spec d0 m (h n)).1
    have N := ae_of_ae_map M.aemeasurable (stationary_spec d0 m (h n)).2.1.nonneg
    have I := integrable_pow_of_memLp (MessageLaw.stationary_norm d0 m (h n) p).1 (le_refl k)
    rw [field_eq d0 (show ((q:ℝ),v n) ∈ quadrant from ⟨m,h n⟩),physical,
      lintegral_map (by fun_prop) M,← ofReal_integral_eq_lintegral_ofReal
        (show Integrable (fun w => |stationary d q (v n) w|^k) (poisson d) by
          simpa only [← abs_pow] using I.abs) (.of_forall fun _ => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact (integral_congr_ae (N.mono fun w t => by rw [abs_of_nonneg t])).trans_le (e q ⟨le_rfl,le_rfl⟩)
  have T : (∫⁻ x, ENNReal.ofReal (|x|^k) ∂(law hd q).law) < ∞ :=
    (R.trans (liminf_le_of_le (by isBoundedDefault) (fun _ e => by
      obtain ⟨n,l,s⟩ := (e.and B).exists
      exact l.trans s))).trans_lt
      ENNReal.ofReal_lt_top
  have g : Integrable (fun x => |x|^k) (law hd q).law :=
    ⟨by fun_prop,(hasFiniteIntegral_iff_ofReal (.of_forall fun _ => by positivity)).mpr T⟩
  exact g.mono' (by fun_prop) (.of_forall fun x => by simp [Real.norm_eq_abs])

end SparseLaw.Slope.Survival.Corner
