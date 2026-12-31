module

public import SparseLaw.Slope.ClosedLaw
public import SparseLaw.Slope.Geometric
public import SparseLaw.Slope.InteriorMass
public import SparseLaw.Eigen.Laws

@[expose] public section


/-! # A surviving zero-width selection at every interior price

Upper tightness by comparison with a trial price excludes escape.
The positive-width lower estimate rules out collapse. Pass to the
limit in the fixed equation, then thin and skip the zero-width law.
-/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Stationary Stationary.Tree
variable {d : ℝ≥0} {q : ℝ} {v p : ℕ → ℝ}

def physical (d : ℝ≥0) (q η : ℝ) := (poisson d).map (stationary d q η)

theorem select (hd : 1 < (d:ℝ)) (hq : q ∈ Ioo (0:ℝ) 1)
    (hp : ∀ n, 0 < p n) (P : Tendsto p atTop (𝓝 q))
    (hv : ∀ n, 0 < v n) (V : Tendsto v atTop (𝓝 0)) :
    ∃ (a : RealLaw) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => pm ⟨physical d (p (φ n)) (v (φ n)),
        (stationary_spec (zero_lt_one.trans hd) (hp _) (hv _)).2.1.prob⟩) atTop (𝓝 (pm a)) ∧
      Fixed d q 0 a.law ∧ a.law ≠ Measure.dirac 0 := by
  have dp := zero_lt_one.trans hd
  have h n := stationary_spec dp (hp n) (hv n)
  let b (n : ℕ) : RealLaw := ⟨physical d (p n) (v n),(h n).2.1.prob⟩
  let L (n : ℕ) := pm (b n)
  have Z : Tendsto v atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨V,.of_forall hv⟩
  obtain ⟨u,qu,u1⟩ := exists_between hq.2
  have hl := half_pos hq.1
  have B := P.eventually (Icc_mem_nhds (half_lt_self hq.1) qu)
  have tight : IsTightMeasureSet (range fun n => (L n : Measure ℝ)) := by
    apply Eigen.tight_range
    intro ε he
    obtain ⟨K,k,T⟩ := MessageLaw.tight hd hl (hq.1.trans qu) he
    refine ⟨Icc 0 K,isCompact_Icc,?_⟩
    filter_upwards [B,Z.eventually T] with n hn z
    change (physical d (p n) (v n)).real _ ≤ _
    rw [physical,measureReal_def,Measure.map_apply (h n).1 measurableSet_Icc.compl]
    refine le_trans ?_ (z _ hn)
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [ae_of_ae_map (h n).1.aemeasurable (h n).2.1.nonneg] with w hw using
      fun hw' => lt_of_not_ge fun e => hw' ⟨hw,e⟩
  obtain ⟨μ, -, φ,hφ,t⟩ := (isCompact_closure_of_isTightMeasureSet (S := range L)
    (tight.subset (by rintro _ ⟨_,⟨j,rfl⟩,rfl⟩; exact ⟨j,rfl⟩))).tendsto_subseq
      fun j => subset_closure (mem_range_self j)
  let a : RealLaw := ⟨μ,μ.prop⟩
  have M : Tendsto (fun n => pm (b (φ n))) atTop (𝓝 (pm a)) := t
  have F : Fixed d q 0 a.law := closed_fixed (m := fun n => b (φ n)) dp hq.1 (ds := fun _ => d) tendsto_const_nhds
    (P.comp hφ.tendsto_atTop) (V.comp hφ.tendsto_atTop) (fun n => (hv _).le)
    (fun n => (h (φ n)).2.1) M
  refine ⟨a,φ,hφ,M,F,?_⟩
  obtain ⟨c,cp,S⟩ := sizable_interior hd u1
  have high : ENNReal.ofReal c ≤ a.law (Ici c) := by
    apply keep_closed isClosed_Ici M
    filter_upwards [hφ.tendsto_atTop.eventually (B.and (Z.eventually S))] with n hh
    have e := hh.2 (p (φ n)) ⟨hp _,hh.1.2⟩
    change ENNReal.ofReal c ≤ (physical d _ _) _
    rw [physical,Measure.map_apply (h _).1 measurableSet_Ici]
    refine (ENNReal.ofReal_le_ofReal e).trans ?_
    rw [ofReal_measureReal]
    exact measure_mono fun w hw => show c ≤ stationary d (p (φ n)) (v (φ n)) w from le_of_lt hw
  intro bad
  simp [bad,cp.not_ge] at high

end SparseLaw.Slope.Survival
