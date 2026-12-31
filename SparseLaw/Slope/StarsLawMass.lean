module

public import SparseLaw.Slope.StarsLaw
public import SparseLaw.Slope.InteriorMass

@[expose] public section


/-! # Uniform probability of the two-star event -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal
noncomputable section
namespace SparseLaw.Slope.Stars
open Flow Stationary.Tree

private lemma single_mass {G : Set Env} (mG : MeasurableSet G) (d : ℝ≥0) :
    MeasurableSet (single G) ∧ (poisson d).real (single G) =
      (poissonMeasure d).real {0} * ((poissonMeasure d).real {1} * (poisson d).real G) := by
  have P : MeasurePreserving (fun z : ℕ → Env => z 0) (lists d) (poisson d) :=
    ⟨measurable_pi_apply 0, infinitePi_eval _ 0⟩
  let S : Set Star := (({0} : Set ℕ) ×ˢ univ) ×ˢ
    (({1} : Set ℕ) ×ˢ ((fun z : ℕ → Env => z 0) ⁻¹' G))
  have mS : MeasurableSet S := ((measurableSet_singleton _).prod MeasurableSet.univ).prod
    ((measurableSet_singleton _).prod (P.measurable mG))
  have E : single G = unpack ⁻¹' S := by
    ext e
    simp [single, child, S]
  rw [E, (unpack_preserving d).measureReal_preimage mS.nullMeasurableSet]
  refine ⟨measurable_unpack mS, ?_⟩
  unfold S
  rw [measureReal_prod_prod, measureReal_prod_prod, measureReal_prod_prod,
    probReal_univ, mul_one, P.measureReal_preimage mG.nullMeasurableSet]

private lemma good_mass {d : ℝ≥0} {q t v h B : ℝ}
    (Q : Solution d q v (stationary d q v)) (T : Solution d t v (stationary d t v))
    (L : h ≤ (poisson d).real {w | h < stationary d q v w})
    (U : (poisson d).real {w | B < stationary d q v w} ≤ h/4)
    (V : (poisson d).real {w | B < stationary d t v w} ≤ h/4) :
    MeasurableSet (good d q t v h (max h B)) ∧
      h/2 ≤ (poisson d).real (good d q t v h (max h B)) := by
  refine ⟨(Q.meas measurableSet_Icc).inter (T.meas measurableSet_Icc), ?_⟩
  have H : h ≤ (poisson d).real (good d q t v h (max h B)) + (h/4 + h/4) := by
    refine L.trans (le_trans ?_ (add_le_add le_rfl (add_le_add U V)))
    refine le_trans ?_ ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_union_le _ _)))
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [T.nn] with w hw
    intro a
    by_cases b : B < stationary d q v w
    · exact Or.inr (Or.inl b)
    by_cases c : B < stationary d t v w
    · exact Or.inr (Or.inr c)
    exact Or.inl ⟨⟨le_of_lt a, (le_of_not_gt b).trans (le_max_right _ _)⟩,
      hw, (le_of_not_gt c).trans (le_max_right _ _)⟩
  linarith

theorem event_mass {d : ℝ≥0} {l u : ℝ} (hd : 1 < (d:ℝ)) (hl : 0 < l)
    (hu : 0 < u) (hu' : u < 1) :
    ∃ h R β : ℝ, 0 < h ∧ h ≤ R ∧ 0 < β ∧ ∀ᶠ v in 𝓝[>] (0:ℝ),
      ∀ q ∈ Set.Icc l u, ∀ t ∈ Set.Icc l u,
        MeasurableSet (event (good d q t v h R)) ∧
          β ≤ (roots d).real (event (good d q t v h R)) := by
  have pd := zero_lt_one.trans hd
  have pl := hl
  obtain ⟨h, ph, L⟩ := sizable_interior hd hu'
  obtain ⟨B, _, U⟩ := MessageLaw.tight hd pl hu (show 0 < h/4 by positivity)
  let π := fun n : ℕ => (poissonMeasure d).real {n}
  have p (n) : 0 < π n := degree_mass_pos pd n
  refine ⟨h, max h B, π 1 * (π 2 * (π 0 * (π 1 * (h/2)) * (h/2))^2), ph,
    le_max_left _ _, ?_, ?_⟩
  · have := p 0
    have p1 := p 1
    have p2 := p 2
    positivity
  filter_upwards [L, U, self_mem_nhdsWithin] with v lv uv hv
  intro q hq t ht
  obtain ⟨mG, g⟩ := good_mass (stationary_solution pd (pl.trans_le hq.1) hv)
    (stationary_solution pd (pl.trans_le ht.1) hv) (lv q ⟨hl.trans_le hq.1,hq.2⟩) (uv q hq) (uv t ht)
  obtain ⟨mS, s⟩ := single_mass mG d
  refine ⟨twice_meas (mS.prod mG), le_trans ?_ (twice_lower (mS.prod mG) d)⟩
  rw [measureReal_prod_prod, s]
  unfold π
  have p0 := degree_mass_pos pd 0
  have p1 := degree_mass_pos pd 1
  have p2 := degree_mass_pos pd 2
  gcongr

end SparseLaw.Slope.Stars
