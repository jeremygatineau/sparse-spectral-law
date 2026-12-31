module

public import SparseLaw.Slope.PoissonHarmonic

@[expose] public section


/-! # Removing the pure dilation from the harmonic identity

In the unconditioned notation remove a residual pair (0,0).
It contributes dχ² times the old function at t/(dq) to both the
ordinary and squared operators. The resulting identity is the skipped
one with the common factor s(1-r₀) left on both sides.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
open PoissonLaw
local notation "E" => ENNReal.ofReal
variable {d : ℝ≥0} {q t : ℝ} {a : RealLaw}
  (hd : 0 < (d:ℝ)) (hq : 0 < q) (ha : ∀ᵐ y ∂a.law, 0 ≤ y) (ht : 0 < t)

include hq ha in
lemma empty_probability (fixed : (inputPair d 0 a).map (update q 1) = a.law) :
    (inputPair d 0 a) {(0,0)} = a.law {0} ^ 2 := by
  have h : ∀ᵐ u ∂(mixture d 0 a).law, 0 ≤ u :=
    PoissonMoments.mixture_ge d 0 (fun i => measurable_pi_apply i) fun i =>
      ae_of_ae_map (measurable_pi_apply i).aemeasurable (p := fun y => 0 ≤ y)
        (by rw [iidLaw, infinitePi_eval]; exact ha)
  have e : a.law {0} = (mixture d 0 a).law {0} := by
    conv_lhs => rw [← fixed, Measure.map_apply (measurable_update q 1) (measurableSet_singleton _)]
    have b : update q 1 ⁻¹' {0} =ᵐ[inputPair d 0 a] univ ×ˢ ({0} : Set ℝ) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,Measure.quasiMeasurePreserving_snd.ae h]
        with z l r
      have p : 0 < q + z.1*z.2 := by positivity
      simp [update,div_eq_zero_iff,p.ne']
    rw [measure_congr b, inputPair,Measure.prod_prod, measure_univ,one_mul]
  rw [e,inputPair, ← singleton_prod_singleton,Measure.prod_prod,sq]

include hd hq ha ht in
private lemma split_zero (fixed : (inputPair d 0 a).map (update q 1) = a.law) (k : ℕ) :
    (∫⁻ z, action d q a t (k+1) z ∂inputPair d 0 a) =
      E d * (a.law {0})^2 * H d a (t/(d*q)) +
      ∫⁻ z in {(0,0)}ᶜ, action d q a t (k+1) z ∂inputPair d 0 a := by
  have c : same d q 1 0 0 t = 1 := by unfold same Q V; field_simp; ring
  have b : cross d q 1 0 0 t = 0 := by simp [cross]
  have v : A d q 1 0 0 t = t/(d*q) := by unfold A Q V; field_simp; ring
  rw [← lintegral_add_compl _ (measurableSet_singleton ((0,0) : ℝ × ℝ)),lintegral_singleton,
    empty_probability hq ha fixed]
  simp only [action,c,b,v,one_pow,zero_pow (Nat.succ_ne_zero _),mul_one,mul_zero,
    ENNReal.ofReal_zero,zero_mul,add_zero]
  rw [mul_right_comm]

/-- The unnormalized harmonic kernel after removal of the single-child term. -/
def shortened (d : ℝ≥0) (q : ℝ) (a : RealLaw) (t : ℝ) :=
  H d a t - E d * (a.law {0})^2 * H d a (t/(d*q))

include hd hq ha ht in
theorem skipped_harmonic (fixed : (inputPair d 0 a).map (update q 1) = a.law)
    (active : a.law (Ioi 0) ≠ 0) :
    (∫⁻ z in {(0,0)}ᶜ, action d q a t 1 z ∂inputPair d 0 a) = shortened d q a t ∧
    (∫⁻ z in {(0,0)}ᶜ, action d q a t 2 z ∂inputPair d 0 a) < shortened d q a t ∧
    0 < shortened d q a t := by
  have e := poisson_harmonic hd hq ha ht fixed
  have s := poisson_strict hd hq ha ht fixed active
  rw [split_zero hd hq ha ht fixed 0] at e
  rw [split_zero hd hq ha ht fixed 1] at s
  have f := ((H_bound hd ha ht.le).trans_lt ENNReal.ofReal_lt_top).ne
  have j := (ENNReal.add_ne_top.mp (e.trans_ne f)).1
  unfold shortened
  rw [← e, ENNReal.add_sub_cancel_left j]
  have l := lt_of_add_lt_add_left (s.trans_eq e.symm)
  exact ⟨rfl,l,bot_le.trans_lt l⟩

end SparseLaw.Slope.LogInsert
