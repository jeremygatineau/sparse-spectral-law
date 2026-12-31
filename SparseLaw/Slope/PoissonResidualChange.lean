module

public import SparseLaw.Slope.PoissonPairDerivative

@[expose] public section


/-! # The one-child subtraction commutes with the first deletion -/
open MeasureTheory Set Real Filter Topology
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open Weak Inward Inward.Oscillation Slightly
variable (L : Lists) (U V : LogProb) {t : ℝ} {H : Sums → ℝ} {g : ℝ → ℝ}
  (h : Oscillation L.d H g)
  (m : ∀ P : LogProb, Integrable H (L.atLaw P).pair)

include h in
lemma step_int (P : LogProb) :
    Integrable (Inward.step L.d H (U.pair V)) (L.atLaw P).pair := by
  have a := (L.atLaw P).pair_nn
  refine .of_bound ((h.step_measurable U V).aestronglyMeasurable.congr ?_) _
    (a.mono fun _ j => h.step_le j.1 j.2 U V)
  filter_upwards [a] with z w
  rw [Function.comp_apply,pos_eq w.1 w.2]

include h m in
lemma kept_read (P : LogProb) (e : ∀ x, H (0,x) = 0) :
    (∫ z, H z ∂(L.atLaw P).kept) = (∫ z, H z ∂(L.atLaw P).pair) -
      L.s*L.r*(∫ x, H (addMark L.d true (0,0) x) ∂P.law) := by
  let T := L.atLaw P
  have j := m P
  rw [T.pair_decomposition] at j ⊢
  obtain ⟨a,c⟩ := integrable_add_measure.mp j
  obtain ⟨u,v⟩ := integrable_add_measure.mp c
  rw [integral_add_measure a c,integral_add_measure u v,integral_smul_measure,
    integral_smul_measure,smul_eq_mul,smul_eq_mul,
    ENNReal.toReal_ofReal (mul_pos T.hs T.rp).le]
  have z : (∫ y, H y ∂T.inputs.map (fun x => ((0:ℝ),x))) = 0 := by
    have l : ∀ᵐ y ∂T.inputs.map (fun x => ((0:ℝ),x)), y.1 = 0 :=
      (ae_map_iff (by fun_prop) (measurableSet_eq_fun measurable_fst measurable_const)).mpr
        (.of_forall fun _ => rfl)
    exact integral_eq_zero_of_ae (l.mono fun y w => by simpa [← w] using e y.2)
  have w : (∫ y, H y ∂T.sole) = ∫ x, H (addMark L.d true (0,0) x) ∂P.law := by
    have k : T.sole = P.law.map (addMark L.d true (0,0)) := by
      change (P.law.map exp).map (fun x : ℝ => (x/L.d,(0:ℝ))) = _
      rw [Measure.map_map (by fun_prop) measurable_exp]
      congr 1
      funext x
      simp [addMark]
    rw [k]
    have l := addMark_nn L.dp (z := (0,0)) le_rfl le_rfl true
    have a : ∀ᵐ x ∂P.law.map (addMark L.d true (0,0)), 0 ≤ x.1 ∧ 0 ≤ x.2 := by
      have s : MeasurableSet {x : Sums | 0 ≤ x.1 ∧ 0 ≤ x.2} := by simp only [ofPred_and]; measurability
      exact (ae_map_iff (addMark_meas _ _ _).aemeasurable s).mpr (.of_forall l)
    have j := integral_map (μ := P.law) (addMark_meas L.d true (0,0)).aemeasurable h.meas.aestronglyMeasurable
    refine Eq.trans (integral_congr_ae ?_) (j.trans (integral_congr_ae ?_))
    · filter_upwards [a] with x b
      rw [Function.comp_apply,pos_eq b.1 b.2]
    exact .of_forall fun x => by dsimp only; rw [Function.comp_apply,pos_eq (l x).1 (l x).2]
  erw [z,w,mul_zero,zero_add]
  change _ = L.s*L.r*_+_ - _
  ring

include h m
theorem residual_deriv (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ)
    (e : n = 0 → ∀ x, H (0,x) = 0) :
    HasDerivWithinAt (fun x => ∫ z, H z ∂(L.along U V x).residual n)
      (L.d*L.s*(∫ z, Inward.step L.d H (U.pair V) z ∂(L.along U V t).residual (n+1)))
      (Icc 0 1) t := by
  have f := L.full_deriv U V h m ht
  match n with
  | n+2 => exact f
  | 1 =>
    have j (x : ℝ) := (L.along U V x).split_mean (m (U.blend V x))
    have v := f.sub_const ((1-L.s)^2 * H (0,0))
    refine v.congr (fun x _ => ?_) ?_
    all_goals exact (eq_sub_iff_add_eq'.mpr (j _).symm)
  | 0 =>
    let G := fun x => H (addMark L.d true (0,0) x)
    let a := ∫ x, G x ∂U.law
    let b := ∫ x, G x ∂V.law
    have i (P : LogProb) : Integrable G P.law := h.mark le_rfl le_rfl P true
    have w (x : ℝ) (p : x ∈ Icc (0:ℝ) 1) :
        (∫ z, H z ∂(L.along U V x).kept) = (∫ z, H z ∂(L.along U V x).pair) -
          L.s*L.r*((1-x)*a+x*b) := by
      rw [along,L.kept_read h m _ (e rfl),U.blend_law V p]
      change _ - _*(∫ x, G x ∂_) = _
      rw [integral_add_measure ((i U).smul_measure ENNReal.ofReal_ne_top)
        ((i V).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
        ENNReal.toReal_ofReal (sub_nonneg.mpr p.2),ENNReal.toReal_ofReal p.1]
      rfl
    have j := (L.along U V t).split_mean (L.step_int U V h (U.blend V t))
    have z : Inward.step L.d H (U.pair V) (0,0) = b-a := by
      have o : (fun x => H (addMark L.d false (0,0) x)) = fun _ => 0 := by
        funext x; exact e rfl _
      rw [Inward.step,o]
      simp only [LogPair.applyDiff,integral_zero,sub_zero,add_zero]
      rfl
    change (∫ z, Inward.step L.d H (U.pair V) z ∂(L.along U V t).pair) =
      (1-L.s)^2 * Inward.step L.d H (U.pair V) (0,0)+_ at j
    rw [z] at j
    have c := ((((hasDerivAt_id' t).const_sub 1).mul_const a).add
      ((hasDerivAt_id' t).mul_const b)).const_mul (L.s*L.r)
    have v := f.sub c.hasDerivWithinAt
    rw [j] at v
    have l : L.s*L.r = L.d*L.s*(1-L.s)^2 := by unfold r skipProb; ring
    rw [l,show -(1:ℝ)*a+1*b = b-a by ring] at v
    rw [show ∀ y : ℝ, L.d*L.s*((1-L.s)^2*(b-a)+y)-L.d*L.s*(1-L.s)^2*(b-a) =
      L.d*L.s*y by intro y; ring] at v
    rw [← l] at v
    exact v.congr w (w t ht)

end SparseLaw.Slope.LogInsert.Lists
