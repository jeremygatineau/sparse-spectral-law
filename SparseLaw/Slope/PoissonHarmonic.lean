module

public import SparseLaw.Slope.LogInsert
public import SparseLaw.Tree.Mixture
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The harmonic identity for unrestricted Poisson lists

The marks include the atom at zero. Deletion works
without conditioning and costs exactly d. Using nonnegative integrals
avoids any moment assumption on the fixed law.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
open PoissonLaw
local notation "E" => ENNReal.ofReal
variable {d : ℝ≥0} {q t : ℝ} {a : RealLaw}

def H (d : ℝ≥0) (a : RealLaw) (t : ℝ) := ∫⁻ y, E (kernel d t y) ∂a.law

def action (d : ℝ≥0) (q : ℝ) (a : RealLaw) (t : ℝ) (k : ℕ) (z : ℝ × ℝ) :=
  E (d * same d q 1 z.1 z.2 t ^ k) * H d a (A d q 1 z.1 z.2 t) +
  E (d * cross d q 1 z.1 z.2 t ^ k) * H d a (B d q 1 z.1 z.2 t)

private lemma mH : Measurable (H d a) :=
  (show Measurable (fun z : ℝ × ℝ => E (kernel d z.1 z.2)) by unfold kernel; fun_prop).lintegral_prod_right'

private lemma mAction (k : ℕ) : Measurable (action d q a t k) := by
  unfold action
  apply Measurable.add <;> apply Measurable.mul
  · unfold same Q V; fun_prop
  · exact mH.comp (by unfold A Q V; fun_prop)
  · unfold cross Q V; fun_prop
  · exact mH.comp (by unfold B Q V; fun_prop)

private lemma nn (d : ℝ≥0) (ha : ∀ᵐ y ∂a.law, 0 ≤ y) : ∀ᵐ u ∂(mixture d 0 a).law, 0 ≤ u :=
  PoissonMoments.mixture_ge d 0 (fun i => measurable_pi_apply i) fun i =>
    ae_of_ae_map (measurable_pi_apply i).aemeasurable (p := fun y => 0 ≤ y)
      (by rw [iidLaw, infinitePi_eval]; exact ha)

private lemma both (d : ℝ≥0) (ha : ∀ᵐ y ∂a.law, 0 ≤ y) :
    ∀ᵐ z ∂inputPair d 0 a, 0 ≤ z.1 ∧ 0 ≤ z.2 :=
  (Measure.quasiMeasurePreserving_fst.ae (nn d ha)).and
    (Measure.quasiMeasurePreserving_snd.ae (nn d ha))

variable (hd : 0 < (d:ℝ)) (hq : 0 < q) (ha : ∀ᵐ y ∂a.law, 0 ≤ y) (ht : 0 < t)

include hd ha in
lemma H_bound (ht0 : 0 ≤ t) : H d a t ≤ E d := by
  have b : (∫⁻ _ : ℝ, E d ∂a.law) = E d := by simp
  refine le_trans (lintegral_mono_ae ?_) b.le
  filter_upwards [ha] with y hy
  unfold kernel
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (by positivity)]
  field_simp
  nlinarith [mul_nonneg ht0 hy]

include hd ha hq ht in
/-- At an unconditioned zero-floor fixed law, the two insertions
reassemble the entire harmonic function. -/
theorem poisson_harmonic (fixed : (inputPair d 0 a).map (update q 1) = a.law) :
    (∫⁻ z, action d q a t 1 z ∂inputPair d 0 a) = H d a t := by
  let P := (mixture d 0 a).law
  let f (z : ℝ × ℝ) := E (t*q/(q+z.2*V d z.1 t)^2)
  let g (z : ℝ × ℝ) := E (t*z.2^2/(q+z.2*V d z.1 t)^2)
  let l (z : ℝ × ℝ) := ∫⁻ y, E y * f (z.1,z.2+y/d) ∂a.law
  let r (z : ℝ × ℝ) := ∫⁻ y, E y * g (z.1+y/d,z.2) ∂a.law
  have mf : Measurable f := by unfold f V; fun_prop
  have mg : Measurable g := by unfold g V; fun_prop
  have ml : Measurable l := (show Measurable (fun z : (ℝ × ℝ) × ℝ =>
    E z.2 * f (z.1.1,z.1.2+z.2/d)) by fun_prop).lintegral_prod_right'
  have mr : Measurable r := (show Measurable (fun z : (ℝ × ℝ) × ℝ =>
    E z.2 * g (z.1.1+z.2/d,z.1.2)) by fun_prop).lintegral_prod_right'
  have L : (∫⁻ z, l z ∂P.prod P) = ∫⁻ z, E z.2 * f z ∂P.prod P := by
    rw [lintegral_prod _ ml.aemeasurable, lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun s => ?_
    simpa only [l,P,sub_zero] using (mecke d 0 a hd ha (F := fun u => f (s,u)) (by fun_prop)).symm
  have R : (∫⁻ z, r z ∂P.prod P) = ∫⁻ z, E z.1 * g z ∂P.prod P := by
    rw [lintegral_prod_symm _ mr.aemeasurable, lintegral_prod_symm _ (by fun_prop)]
    refine lintegral_congr fun u => ?_
    simpa only [r,P,sub_zero] using (mecke d 0 a hd ha (F := fun s => g (s,u)) (by fun_prop)).symm
  calc
    _ = ∫⁻ z, l z + r z ∂P.prod P := by
      apply lintegral_congr_ae
      filter_upwards [both d ha] with z hz
      obtain ⟨hs,hu⟩ := hz
      obtain ⟨c,b,-⟩ := weights hd hq zero_le_one hs hu ht
      simp only [action,H,pow_one]
      rw [← lintegral_const_mul _ (by unfold kernel; fun_prop),
        ← lintegral_const_mul _ (by unfold kernel; fun_prop)]
      apply congrArg₂ (· + ·)
      · apply lintegral_congr_ae
        filter_upwards [ha] with y hy
        rw [← ENNReal.ofReal_mul (mul_pos hd c).le, mul_assoc, (harmonic_terms hd hq hs hu ht hy).1]
        unfold f
        rw [← ENNReal.ofReal_mul hy]
        congr 1
        field_simp
      · apply lintegral_congr_ae
        filter_upwards [ha] with y hy
        rw [← ENNReal.ofReal_mul (mul_nonneg hd.le b), mul_assoc, (harmonic_terms hd hq hs hu ht hy).2]
        unfold g V
        rw [← ENNReal.ofReal_mul hy]
        congr 1
        field_simp
        ring
    _ = ∫⁻ z, E z.2 * f z + E z.1 * g z ∂P.prod P := by
      rw [lintegral_add_left ml, L, R, lintegral_add_left (by fun_prop)]
    _ = _ := by
      unfold H
      rw [← fixed,lintegral_map (by unfold kernel; fun_prop) (measurable_update q 1)]
      apply lintegral_congr_ae
      filter_upwards [both d ha] with z hz
      obtain ⟨hs,hu⟩ := hz
      unfold f g update kernel V
      rw [← ENNReal.ofReal_mul hu, ← ENNReal.ofReal_mul hs, ← ENNReal.ofReal_add
        (by positivity) (by positivity)]
      congr 1
      field_simp
      ring

include hd ht in
lemma H_pos (active : a.law (Ioi 0) ≠ 0) : 0 < H d a t := by
  apply pos_of_ne_zero
  intro h
  have z := (lintegral_eq_zero_iff (show Measurable (fun y => E (kernel d t y)) by
    unfold kernel; fun_prop)).mp h
  obtain ⟨y,(hy : 0 < y),e⟩ := ((frequently_ae_mem_iff.mpr active).and_eventually z).exists
  exact (ENNReal.ofReal_pos.mpr (by unfold kernel; positivity : 0 < kernel d t y)).ne' e

include hd hq ha ht in
private lemma action_real {z : ℝ × ℝ} (hs : 0 ≤ z.1) (hu : 0 ≤ z.2) (k : ℕ) :
    action d q a t k z = E (d*(same d q 1 z.1 z.2 t ^ k * (H d a (A d q 1 z.1 z.2 t)).toReal +
      cross d q 1 z.1 z.2 t ^ k * (H d a (B d q 1 z.1 z.2 t)).toReal)) := by
  obtain ⟨c,b,-⟩ := weights hd hq zero_le_one hs hu ht
  have a0 : 0 ≤ A d q 1 z.1 z.2 t := by unfold A Q V; positivity
  have b0 : 0 ≤ B d q 1 z.1 z.2 t := by unfold B Q V; positivity
  have i := ((H_bound hd ha a0).trans_lt ENNReal.ofReal_lt_top).ne
  have j := ((H_bound hd ha b0).trans_lt ENNReal.ofReal_lt_top).ne
  rw [mul_add, ← mul_assoc, ← mul_assoc, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (d:ℝ)*same d q 1 z.1 z.2 t^k),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (d:ℝ)*cross d q 1 z.1 z.2 t^k),
    ENNReal.ofReal_toReal i, ENNReal.ofReal_toReal j]
  rfl

include hd hq ha ht in
/-- Strict loss under squared weights, even for a fixed law with a zero atom. -/
theorem poisson_strict (fixed : (inputPair d 0 a).map (update q 1) = a.law)
    (active : a.law (Ioi 0) ≠ 0) :
    (∫⁻ z, action d q a t 2 z ∂inputPair d 0 a) < H d a t := by
  have le : action d q a t 2 ≤ᵐ[inputPair d 0 a] action d q a t 1 := by
    filter_upwards [both d ha] with z hz
    obtain ⟨c,b,e,l⟩ := weights hd hq zero_le_one hz.1 hz.2 ht
    have c' : same d q 1 z.1 z.2 t ^ 2 ≤ same d q 1 z.1 z.2 t := by nlinarith
    have b' : cross d q 1 z.1 z.2 t ^ 2 ≤ cross d q 1 z.1 z.2 t := by nlinarith
    simp only [action,pow_one]
    gcongr
  have size := active
  rw [← fixed, Measure.map_apply (measurable_update q 1) measurableSet_Ioi] at size
  rw [← poisson_harmonic hd hq ha ht fixed]
  refine lintegral_strict_mono_of_ae_le_of_ae_lt_on (mAction _).aemeasurable
    ((lintegral_mono_ae le).trans_lt ((poisson_harmonic hd hq ha ht fixed).trans_lt
      ((H_bound hd ha ht.le).trans_lt ENNReal.ofReal_lt_top))).ne le size ?_
  filter_upwards [both d ha] with z hz h
  obtain ⟨hs,hu⟩ := hz
  have u : 0 < z.2 := by
    rcases hu.eq_or_lt with e|p
    · simp [mem_preimage,update,← e] at h
    · exact p
  have p : 0 < B d q 1 z.1 z.2 t := by unfold B Q V; positivity
  have i := ENNReal.toReal_pos (H_pos hd p active).ne'
    ((H_bound hd ha p.le).trans_lt ENNReal.ofReal_lt_top).ne
  have l := mul_lt_mul_of_pos_left
    (squared_strict hd hq hs ht u (ENNReal.toReal_nonneg (a := H d a (A d q 1 z.1 z.2 t))) i) hd
  rw [action_real hd hq ha ht hs hu, action_real hd hq ha ht hs hu, pow_one, pow_one]
  exact (ENNReal.ofReal_lt_ofReal_iff ((by positivity : 0 ≤ (d:ℝ)*
    (same d q 1 z.1 z.2 t ^ 2 * (H d a (A d q 1 z.1 z.2 t)).toReal +
     cross d q 1 z.1 z.2 t ^ 2 * (H d a (B d q 1 z.1 z.2 t)).toReal)).trans_lt l)).mpr l

end SparseLaw.Slope.LogInsert
