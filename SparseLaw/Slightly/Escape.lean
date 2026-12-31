module

public import SparseLaw.Slightly.Negative
public import SparseLaw.Slightly.Moments

@[expose] public section


/-! # The balance of small moments

Let ν be a fixed law, and split it at X = 1. Let x be X on X ≥ 1, let y be 1/X on X < 1, and let p and q be
the masses of the two parts. The recursion bounds A = E x^γ and B = E y^γ by moments of the sums x+x', x+y,
y+y' and of the parallel sums of (x,y) and (y,y'), up to bounded terms (`balance`). The two inequalities for
the small power and the concavity of t^γ relate these moments (`sum_par`, `sum_same` and `negative` in `Slightly/Relations`). -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slightly

variable {c γ : ℝ} {ν : Measure ℝ≥0∞}

/-- The part X ≥ 1. -/
def hi (ν : Measure ℝ≥0∞) : Measure ℝ≥0∞ := ν.restrict (Ici 1)
/-- The law of 1/X on the part X < 1. -/
def lo (ν : Measure ℝ≥0∞) : Measure ℝ≥0∞ := (ν.restrict (Iio 1)).map fun X => X⁻¹

instance [IsFiniteMeasure ν] : IsFiniteMeasure (hi ν) := by unfold hi; infer_instance
instance [IsFiniteMeasure ν] : IsFiniteMeasure (lo ν) := by unfold lo; infer_instance

lemma hi_lo : ν = hi ν + (lo ν).map fun X => X⁻¹ := by
  rw [lo, Measure.map_map measurable_inv measurable_inv, show ((fun X : ℝ≥0∞ => X⁻¹) ∘ fun X => X⁻¹) = id by
    funext X; simp, Measure.map_id, hi, ← compl_Ici, Measure.restrict_add_restrict_compl measurableSet_Ici]

lemma hi_ge : ∀ᵐ X ∂hi ν, 1 ≤ X := ae_restrict_mem measurableSet_Ici

lemma lo_ge : ∀ᵐ X ∂lo ν, 1 ≤ X := by
  rw [lo, ae_map_iff measurable_inv.aemeasurable measurableSet_Ici]
  filter_upwards [ae_restrict_mem measurableSet_Iio] with X hX
  exact ENNReal.one_le_inv.2 (le_of_lt hX)

lemma hi_top (h : ν {∞} = 0) : hi ν {∞} = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans h.le) zero_le

lemma lo_top (h : ν {0} = 0) : lo ν {∞} = 0 := by
  rw [lo, Measure.map_apply measurable_inv (measurableSet_singleton _)]
  refine le_antisymm ((Measure.restrict_apply_le _ _).trans (le_of_eq ?_)) zero_le
  convert h using 2
  ext X; simp

/-- Integrals over pairs, split into four parts. -/
lemma split [IsFiniteMeasure ν] {F : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞} (mF : Measurable F) : ∫⁻ z, F z ∂ν.prod ν =
    ∫⁻ z, F z ∂(hi ν).prod (hi ν) + ∫⁻ z, F (z.1, z.2⁻¹) ∂(hi ν).prod (lo ν) +
      (∫⁻ z, F (z.2⁻¹, z.1) ∂(hi ν).prod (lo ν) + ∫⁻ z, F (z.1⁻¹, z.2⁻¹) ∂(lo ν).prod (lo ν)) := by
  have e1 : (hi ν).prod ((lo ν).map fun X => X⁻¹) = ((hi ν).prod (lo ν)).map fun z => (z.1, z.2⁻¹) := by
    have := Measure.map_prod_map (hi ν) (lo ν) measurable_id measurable_inv
    rwa [Measure.map_id] at this
  have e2 : ((lo ν).map fun X => X⁻¹).prod (hi ν) = ((hi ν).prod (lo ν)).map fun z => (z.2⁻¹, z.1) := by
    rw [← Measure.prod_swap, e1, Measure.map_map measurable_swap (by fun_prop)]
    rfl
  have e3 : ((lo ν).map fun X => X⁻¹).prod ((lo ν).map fun X => X⁻¹) = ((lo ν).prod (lo ν)).map fun z =>
      (z.1⁻¹, z.2⁻¹) :=
    Measure.map_prod_map _ _ measurable_inv measurable_inv
  conv_lhs => rw [hi_lo (ν := ν), Measure.prod_add, Measure.add_prod, Measure.add_prod, e1, e2, e3]
  rw [lintegral_add_measure, lintegral_add_measure, lintegral_add_measure, lintegral_map mF (by fun_prop),
    lintegral_map mF (by fun_prop), lintegral_map mF (by fun_prop)]
  ring

/-- E x^γ. -/
def pw (γ : ℝ) (m : Measure ℝ≥0∞) : ℝ≥0∞ := ∫⁻ X, X^γ ∂m
/-- E (x + y)^γ. -/
def ps (γ : ℝ) (m m' : Measure ℝ≥0∞) : ℝ≥0∞ := ∫⁻ z, (z.1 + z.2)^γ ∂m.prod m'
/-- E h^γ for the parallel sum h. -/
def ph (γ : ℝ) (m m' : Measure ℝ≥0∞) : ℝ≥0∞ := ∫⁻ z, ((z.1⁻¹ + z.2⁻¹)⁻¹)^γ ∂m.prod m'

section pointwise
variable {X Y : ℝ≥0∞}

private lemma add_one_pow (h0 : 0 < γ) (h1 : γ ≤ 1) (hY : Y ≤ 1) : (X + Y)^γ ≤ X^γ + 1 :=
  (ENNReal.rpow_add_le_add_rpow _ _ h0.le h1).trans (add_le_add le_rfl (ENNReal.rpow_le_one hY h0.le))

private lemma inv_small (hX : 1 ≤ X) : X⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hX

end pointwise

lemma fst_int {m m' : Measure ℝ≥0∞} [IsFiniteMeasure m] [IsFiniteMeasure m'] :
    ∫⁻ z, z.1^γ ∂m.prod m' = m' univ * pw γ m := by
  have := lintegral_prod_mul (μ := m) (ν := m') (f := fun X => X^γ) (g := fun _ => 1) (by fun_prop)
      (by fun_prop)
  simp only [mul_one, lintegral_const, one_mul] at this
  rw [this, mul_comm, pw]

lemma snd_int {m m' : Measure ℝ≥0∞} [IsFiniteMeasure m] [IsFiniteMeasure m'] :
    ∫⁻ z, z.2^γ ∂m.prod m' = m univ * pw γ m' := by
  have := lintegral_prod_mul (μ := m) (ν := m') (f := fun _ => 1) (g := fun X => X^γ) (by fun_prop)
      (by fun_prop)
  simp only [lintegral_const, one_mul] at this
  rw [this, pw]

section balance
variable [IsProbabilityMeasure ν]

lemma mass_split : hi ν univ + lo ν univ = 1 := by
  have := congrArg (fun m : Measure ℝ≥0∞ => m univ) (hi_lo (ν := ν))
  simp only [add_apply, Measure.map_apply measurable_inv .univ, preimage_univ, measure_univ] at this
  exact this.symm

lemma hi_le : hi ν univ ≤ 1 := le_self_add.trans mass_split.le
lemma lo_le : lo ν univ ≤ 1 := le_add_self.trans mass_split.le

/-- An integral over pairs of a bounded function plus powers. -/
private lemma pair_le {m m' : Measure ℝ≥0∞} [IsFiniteMeasure m] [IsFiniteMeasure m'] (hm : m univ ≤ 1)
    (hm' : m' univ ≤ 1)
    {F G : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞} (mG : Measurable G) {C : ℝ≥0∞} (h : ∀ᵐ z ∂m.prod m', F z ≤ G z + C) :
    ∫⁻ z, F z ∂m.prod m' ≤ ∫⁻ z, G z ∂m.prod m' + C := by
  refine (lintegral_mono_ae h).trans ?_
  rw [lintegral_add_left mG, lintegral_const]
  refine add_le_add le_rfl (mul_le_of_le_one_right' ?_)
  rw [← univ_prod_univ, Measure.prod_prod]
  exact mul_le_one' hm hm'

private lemma ae_ge {m m' : Measure ℝ≥0∞} [IsFiniteMeasure m] [IsFiniteMeasure m'] (hm : ∀ᵐ X ∂m, 1 ≤ X)
    (hm' : ∀ᵐ X ∂m', 1 ≤ X) :
    ∀ᵐ z ∂m.prod m', z.1⁻¹ ≤ 1 ∧ z.2⁻¹ ≤ 1 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm,
      Measure.quasiMeasurePreserving_snd.ae hm'] with z a b
  exact ⟨inv_small a, inv_small b⟩

variable (h0 : 0 < γ) (h1 : γ ≤ 1)
include h0 h1

private lemma two_pow {X Y : ℝ≥0∞} (hX : X ≤ 1) (hY : Y ≤ 1) : (X + Y)^γ ≤ 2 :=
  (add_one_pow h0 h1 hY).trans
      ((add_le_add (ENNReal.rpow_le_one hX h0.le) le_rfl).trans one_add_one_eq_two.le)

private lemma sum_pos : ∫⁻ z, (z.1 + z.2)^γ ∂ν.prod ν ≤ ps γ (hi ν) (hi ν) + 2 * (lo ν univ * pw γ (hi ν)) +
    4 := by
  have t (z : ℝ≥0∞ × ℝ≥0∞) (hz : z.1⁻¹ ≤ 1 ∧ z.2⁻¹ ≤ 1) : (z.1 + z.2⁻¹)^γ ≤ z.1^γ + 1 :=
      add_one_pow h0 h1 hz.2
  have a := pair_le (hi_le (ν := ν)) (lo_le (ν := ν)) (measurable_fst.pow_const γ)
      ((ae_ge (hi_ge (ν := ν)) lo_ge).mono t)
  have b := pair_le (F := fun z => (z.1⁻¹ + z.2⁻¹)^γ) (G := fun _ => 0) (C := 2) (lo_le (ν := ν))
      (lo_le (ν := ν)) measurable_const
    ((ae_ge (lo_ge (ν := ν)) lo_ge).mono fun z hz => by rw [zero_add]; exact two_pow h0 h1 hz.1 hz.2)
  have a' := pair_le (F := fun z => (z.2⁻¹ + z.1)^γ) (hi_le (ν := ν)) (lo_le (ν := ν))
      (measurable_fst.pow_const γ)
    ((ae_ge (hi_ge (ν := ν)) lo_ge).mono fun z hz => by rw [add_comm]; exact t z hz)
  rw [fst_int] at a a'
  rw [lintegral_zero, zero_add] at b
  rw [split (add_meas.pow_const γ)]
  calc _ ≤ ps γ (hi ν) (hi ν) + (lo ν univ * pw γ (hi ν) + 1) + ((lo ν univ * pw γ (hi ν) + 1) + 2) :=
        add_le_add (add_le_add le_rfl a) (add_le_add a' b)
    _ = _ := by ring

omit h1 in
private lemma par_pos : ∫⁻ z, (har z.1 z.2)^γ ∂ν.prod ν ≤ ph γ (hi ν) (lo ν) + 3 := by
  have one {X : ℝ≥0∞} (hX : X ≤ 1) : X^γ ≤ 0 + 1 := by rw [zero_add]; exact ENNReal.rpow_le_one hX h0.le
  have a := pair_le (F := fun z => (har z.1 z.2)^γ) (G := fun _ => 0) (C := 1) (hi_le (ν := ν))
      (hi_le (ν := ν)) measurable_const
    ((ae_ge (hi_ge (ν := ν)) hi_ge).mono fun z hz => one (har_le_right.trans hz.2))
  have b := pair_le (F := fun z => (har z.2⁻¹ z.1)^γ) (G := fun _ => 0) (C := 1) (hi_le (ν := ν))
      (lo_le (ν := ν)) measurable_const
    ((ae_ge (hi_ge (ν := ν)) lo_ge).mono fun z hz => one (har_le_left.trans hz.2))
  have d := pair_le (F := fun z => (har z.1⁻¹ z.2⁻¹)^γ) (G := fun _ => 0) (C := 1) (lo_le (ν := ν))
      (lo_le (ν := ν)) measurable_const
    ((ae_ge (lo_ge (ν := ν)) lo_ge).mono fun z hz => one (har_le_left.trans hz.1))
  rw [lintegral_zero, zero_add] at a b d
  rw [split (har_meas.pow_const γ)]
  calc _ ≤ 1 + ph γ (hi ν) (lo ν) + (1 + 1) := add_le_add (add_le_add a le_rfl) (add_le_add b d)
    _ = _ := by ring

omit h1 in
private lemma sum_neg : ∫⁻ z, ((z.1 + z.2)⁻¹)^γ ∂ν.prod ν ≤ ph γ (lo ν) (lo ν) + 3 := by
  have one {X : ℝ≥0∞} (hX : X ≤ 1) : X^γ ≤ 0 + 1 := by rw [zero_add]; exact ENNReal.rpow_le_one hX h0.le
  have a := pair_le (F := fun z => ((z.1 + z.2)⁻¹)^γ) (G := fun _ => 0) (C := 1) (hi_le (ν := ν))
      (hi_le (ν := ν)) measurable_const
    ((ae_ge (hi_ge (ν := ν)) hi_ge).mono fun z hz => one ((ENNReal.inv_le_inv.2 le_self_add).trans hz.1))
  have b := pair_le (F := fun z => ((z.1 + z.2⁻¹)⁻¹)^γ) (G := fun _ => 0) (C := 1) (hi_le (ν := ν))
      (lo_le (ν := ν)) measurable_const
    ((ae_ge (hi_ge (ν := ν)) lo_ge).mono fun z hz => one ((ENNReal.inv_le_inv.2 le_self_add).trans hz.1))
  have d := pair_le (F := fun z => ((z.2⁻¹ + z.1)⁻¹)^γ) (G := fun _ => 0) (C := 1) (hi_le (ν := ν))
      (lo_le (ν := ν)) measurable_const
    ((ae_ge (hi_ge (ν := ν)) lo_ge).mono fun z hz => one ((ENNReal.inv_le_inv.2 le_add_self).trans hz.1))
  rw [lintegral_zero, zero_add] at a b d
  rw [split (F := fun z => ((z.1 + z.2)⁻¹)^γ) (add_meas.inv.pow_const γ)]
  calc _ ≤ 1 + 1 + (1 + ph γ (lo ν) (lo ν)) := add_le_add (add_le_add a b) (add_le_add d le_rfl)
    _ = _ := by ring

private lemma par_neg : ∫⁻ z, ((har z.1 z.2)⁻¹)^γ ∂ν.prod ν ≤
    hi ν univ * pw γ (hi ν) + lo ν univ * pw γ (lo ν) + ps γ (hi ν) (lo ν) + 4 := by
  have a := pair_le (F := fun z => (z.1⁻¹ + z.2)^γ) (G := fun z => z.2^γ) (C := 1) (hi_le (ν := ν))
      (hi_le (ν := ν)) (measurable_snd.pow_const γ)
    ((ae_ge (hi_ge (ν := ν)) hi_ge).mono fun z hz => by rw [add_comm]; exact add_one_pow h0 h1 hz.1)
  have b := pair_le (F := fun z => (z.1⁻¹ + z.2⁻¹)^γ) (G := fun _ => 0) (C := 2) (hi_le (ν := ν))
      (lo_le (ν := ν)) measurable_const
    ((ae_ge (hi_ge (ν := ν)) lo_ge).mono fun z hz => by rw [zero_add]; exact two_pow h0 h1 hz.1 hz.2)
  have d := pair_le (F := fun z => (z.1 + z.2⁻¹)^γ) (G := fun z => z.1^γ) (C := 1) (lo_le (ν := ν))
      (lo_le (ν := ν)) (measurable_fst.pow_const γ)
    ((ae_ge (lo_ge (ν := ν)) lo_ge).mono fun z hz => add_one_pow h0 h1 hz.2)
  rw [snd_int] at a
  rw [fst_int] at d
  rw [lintegral_zero, zero_add] at b
  simp only [har, inv_inv]
  rw [split (F := fun z => (z.1⁻¹ + z.2)^γ) ((measurable_fst.inv.add measurable_snd).pow_const γ)]
  simp only [inv_inv]
  have e : ∫⁻ z, (z.2 + z.1)^γ ∂(hi ν).prod (lo ν) = ps γ (hi ν) (lo ν) := by simp only [ps, add_comm]
  rw [e]
  calc _ ≤ (hi ν univ * pw γ (hi ν) + 1) + 2 + (ps γ (hi ν) (lo ν) + (lo ν univ * pw γ (lo ν) + 1)) :=
        add_le_add (add_le_add a b) (add_le_add le_rfl d)
    _ = _ := by ring

/-- **The balance of the moments.** -/
theorem balance (h : Fixed c ν) (hc : |c| * γ ≤ 1/2) :
    pw γ (hi ν) ≤ ENNReal.ofReal (1/(1-c/3*γ)) * (ENNReal.ofReal (1/3) * (ps γ (hi ν) (hi ν) + 2 *
        (lo ν univ * pw γ (hi ν)) + 4) +
      ENNReal.ofReal (2/3) * (ph γ (hi ν) (lo ν) + 3)) ∧
    pw γ (lo ν) ≤ ENNReal.ofReal (1/(1+c/3*γ)) * (ENNReal.ofReal (1/3) * (ph γ (lo ν) (lo ν) + 3) +
        ENNReal.ofReal (2/3) *
      (hi ν univ * pw γ (hi ν) + lo ν univ * pw γ (lo ν) + ps γ (hi ν) (lo ν) + 4)) := by
  obtain ⟨c1, c2⟩ := abs_le.1 ((abs_mul c γ).trans_le (by rw [abs_of_pos h0]))
  have g s : (grow c s)^γ = ENNReal.ofReal (Real.exp (c/3*γ*s)) := by
    rw [grow, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 2; ring
  have g' s : ((grow c s)⁻¹)^γ = ENNReal.ofReal (Real.exp (-(c/3*γ)*s)) := by
    rw [grow, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2; ring
  have mi : Measurable fun X : ℝ≥0∞ => (X⁻¹)^γ := measurable_inv.pow_const γ
  constructor
  · have a := h.le_mix (f := fun X => X^γ) (measurable_id.pow_const γ) (κ := c/3*γ)
      (by linarith) fun s _ X => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, g]
    refine le_trans (lintegral_mono' Measure.restrict_le_self le_rfl) (a.trans ?_)
    gcongr
    · exact sum_pos h0 h1
    · exact par_pos h0
  · have a := h.le_mix (f := fun X => (X⁻¹)^γ) mi (κ := -(c/3*γ)) (by linarith) fun s _ X => by
      rw [ENNReal.mul_inv (.inl grow_ne_zero) (.inl grow_ne_top), ENNReal.mul_rpow_of_nonneg _ _ h0.le, g']
    rw [sub_neg_eq_add] at a
    refine le_trans ?_ (a.trans ?_)
    · rw [pw, lo, lintegral_map (f := fun X : ℝ≥0∞ => X^γ) (by fun_prop) measurable_inv]
      exact lintegral_mono' Measure.restrict_le_self le_rfl
    · gcongr
      · exact sum_neg h0
      · exact par_neg h0 h1

end balance
end SparseLaw.Slightly
