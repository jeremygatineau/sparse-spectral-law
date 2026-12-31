module

public import SparseLaw.Slightly.Lower
public import SparseLaw.Slightly.NoLarge

@[expose] public section


/-! # The fixed laws are closed under weak limits

Let c ≥ -1/2. A weak limit of fixed laws is again a fixed law (`closed`). It solves the recursion, so only
two other cases have to be excluded. The point mass at zero is excluded by E[X/(1+X)] ≥ min(1, 1+c)/4. The
law with masses 2/3 at zero and 1/3 at infinity is excluded by the bound on small moments: near this law the
moment of order γ would be arbitrarily large. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly

variable {c : ℝ} {ν : Measure ℝ≥0∞} {νs : ℕ → Measure ℝ≥0∞} {cs : ℕ → ℝ}

private lemma markov {γ : ℝ} (hγ : 0 < γ) (m : Measure ℝ≥0∞) (K : ℝ≥0∞) : K^γ * m (Ioi K) ≤ pw γ m := by
  refine le_trans ?_ (mul_meas_ge_le_lintegral (μ := m) (f := fun X => X^γ) (by fun_prop) (K^γ))
  gcongr
  exact fun X hX => ENNReal.rpow_le_rpow (le_of_lt hX) hγ.le

/-- Mass near zero and infinity makes the moment of order γ large. -/
private lemma moment_ge {γ : ℝ} (hγ : 0 < γ) {K : ℝ≥0∞} (hK : 1 ≤ K) :
    K^γ * ν (Iio K⁻¹ ∪ Ioi K) ≤ pw γ (hi ν) + pw γ (lo ν) := by
  have a : hi ν (Ioi K) = ν (Ioi K) := by
    rw [hi, Measure.restrict_apply measurableSet_Ioi, inter_eq_left.2 fun X hX => hK.trans (le_of_lt hX)]
  have b : lo ν (Ioi K) = ν (Iio K⁻¹) := by
    rw [lo, Measure.map_apply measurable_inv measurableSet_Ioi,
        Measure.restrict_apply (measurable_inv measurableSet_Ioi)]
    congr 1; ext X
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Iio]
    rw [ENNReal.lt_inv_iff_lt_inv]
    exact ⟨fun h => h.1, fun h => ⟨h, h.trans_le (ENNReal.inv_le_one.2 hK)⟩⟩
  calc _ ≤ K^γ * (ν (Iio K⁻¹) + ν (Ioi K)) := by gcongr; exact measure_union_le _ _
    _ = K^γ * hi ν (Ioi K) + K^γ * lo ν (Ioi K) := by rw [a, b]; ring
    _ ≤ _ := add_le_add (markov hγ _ _) (markov hγ _ _)

/-- **The fixed laws are closed under weak limits.** -/
theorem closed [IsProbabilityMeasure ν] (h : ∀ n, Fixed (cs n) (νs n)) (h1 : ∀ n, -(1/2) ≤ cs n)
    (hc : Tendsto cs atTop (𝓝 c)) (hν : WeakTo νs ν) : Fixed c ν := by
  have p n := (h n).prob
  have E := recursion_limit h hc hν
  rcases limit_atoms E with ⟨z, t⟩ | z | ⟨z, t⟩
  · exact ⟨inferInstance, z, t, E⟩
  · exfalso
    have ae : ∀ᵐ X ∂ν, X = 0 := by
      rw [ae_iff, show {X : ℝ≥0∞ | ¬X = 0} = {0}ᶜ from rfl, ← measureReal_eq_zero_iff,
          measureReal_compl (measurableSet_singleton _), z]
      simp
    have e : ∫ X, RR 1 X ∂ν = 0 := by
      rw [integral_congr_ae (g := fun _ => 0) (ae.mono fun X hX => by simp [hX, RR, lift_of, Rt]),
          integral_zero]
    have := ge_of_tendsto (hν _ (RR_cont one_pos)) (Eventually.of_forall fun n => (?_ : (1/8:ℝ) ≤ _))
    · linarith
    · refine le_trans ?_ (mean_lower (h n))
      have := le_min (by norm_num : (1/2:ℝ) ≤ 1) (by linarith [h1 n] : 1/2 ≤ 1 + cs n)
      linarith
  · exfalso
    obtain ⟨C, hC⟩ := hc.bddAbove_range
    have hC n : cs n ≤ max C 1 := (hC ⟨n, rfl⟩).trans (le_max_left _ _)
    set D := max C 1
    have D1 : 1 ≤ D := le_max_right _ _
    obtain ⟨γ, hγ⟩ : ∃ γ, γ = 1/(100000*D^2) := ⟨_, rfl⟩
    have γ0 : 0 < γ := by rw [hγ]; positivity
    have γ1 : γ ≤ 1 := by rw [hγ, div_le_one (by positivity)]; nlinarith
    have hν := weak_iff.1 hν
    have ae : ∀ᵐ X ∂ν, X = 0 ∨ X = ∞ := by
      rw [ae_iff, show {X : ℝ≥0∞ | ¬(X = 0 ∨ X = ∞)} = ({0} ∪ {∞})ᶜ from rfl, ← measureReal_eq_zero_iff,
        measureReal_compl (by measurability), measureReal_union (by simp) (measurableSet_singleton _), z, t]
      norm_num
    -- the mass above one
    have H : ν (Ici 1) = ν {∞} := measure_congr (ae.mono fun X hX => by
      rcases hX with rfl | rfl <;> simp [Ici])
    have F : ν (frontier (Ici 1)) = 0 := measure_mono_null (frontier_Ici_subset 1)
      (measure_mono_null (t := {X | ¬(X = 0 ∨ X = ∞)}) (by simp) ae)
    have T : Tendsto (fun n => |(hi (νs n) univ).toReal - 1/3|) atTop (𝓝 0) := by
      have T := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hν F
      have T := (ENNReal.tendsto_toReal (measure_ne_top ν (Ici 1))).comp T
      have e : (ν (Ici 1)).toReal = 1/3 := by rw [H]; exact t
      rw [e] at T
      have := (T.sub_const (1/3)).abs
      rw [sub_self, abs_zero] at this
      have e n : hi (νs n) univ = νs n (Ici 1) := by rw [hi, Measure.restrict_apply_univ]
      simp only [e]; exact this
    -- the mass near zero and infinity
    set K := ENNReal.ofReal ((2/γ^2)^(1/γ))
    have g2 : 1 ≤ 2/γ^2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have K1 : 1 ≤ K := ENNReal.one_le_ofReal.2 (Real.one_le_rpow g2 (by positivity))
    have Kγ : K^γ = ENNReal.ofReal (2/γ^2) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) γ0.le, ← Real.rpow_mul (by positivity),
          one_div_mul_cancel γ0.ne', Real.rpow_one]
    have U : ν (Iio K⁻¹ ∪ Ioi K) = 1 := by
      rw [← prob_compl_eq_zero_iff (measurableSet_Iio.union measurableSet_Ioi)]
      refine measure_mono_null (fun X hX => ?_) ae
      rintro (rfl | rfl)
      · exact hX (.inl (ENNReal.inv_pos.2 ENNReal.ofReal_ne_top))
      · exact hX (.inr ENNReal.ofReal_lt_top)
    have L := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν
        (isOpen_Iio.union isOpen_Ioi : IsOpen (Iio K⁻¹ ∪ Ioi K))
    have L := eventually_lt_of_lt_liminf
        (lt_of_lt_of_le (b := ν (Iio K⁻¹ ∪ Ioi K)) (by rw [U]; exact ENNReal.one_half_lt_one) L)
    obtain ⟨n, n1, n2⟩ := (L.and (T.eventually (ge_mem_nhds (by positivity : (0:ℝ) < γ^2)))).exists
    refine absurd (no_large (h n) (h1 n) (hC n) D1 hγ n2) (not_lt.2 ((le_trans ?_ (moment_ge γ0 K1))))
    calc ENNReal.ofReal (1/γ^2) = K^γ * (1/2) := by
          rw [Kγ, show (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2) by rw [ENNReal.ofReal_div_of_pos two_pos]; simp,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ _ := by rw [one_div]; exact mul_le_mul_right n1.le _

end SparseLaw.Slightly
