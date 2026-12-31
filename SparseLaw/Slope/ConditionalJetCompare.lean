module

public import SparseLaw.Slope.ConditionalJetSide
public import SparseLaw.Slope.ConditionalJetLength
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! # Two-width comparison at one even moment -/
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet.Parameters
open Stationary.Tree AmplitudeEdge
variable (P : Parameters) {D : ℝ≥0} {x y t r : ℝ} {Y Z : Forest Label → ℝ}

lemma price_change {A B c d : ℝ} (a : 0 ≤ A) (b : 0 ≤ B)
    (p : 0 ≤ d) (q : d ≤ 1) (u : 0 ≤ t) (v : 0 ≤ r) :
    |c*A/(1+t*A*B)-d*A/(1+r*A*B)| ≤ |c-d| * |A| + |t-r| * |A^2*B| := by
  have h : 1 ≤ 1+t*A*B := le_add_of_nonneg_right (by positivity)
  have j : 1 ≤ 1+r*A*B := le_add_of_nonneg_right (by positivity)
  have e : c*A/(1+t*A*B)-d*A/(1+t*A*B) = (c-d)*A/(1+t*A*B) := by
    rw [← sub_div,sub_mul]
  have f : d*A/(1+t*A*B)-d*A/(1+r*A*B) =
      -(d*((t-r)*(A^2*B)))/((1+t*A*B)*(1+r*A*B)) := by
    rw [div_sub_div _ _ (by positivity) (by positivity)]
    congr 1
    ring
  apply (abs_sub_le _ (d*A/(1+t*A*B)) _).trans
  rw [e,f,abs_div,abs_div,abs_neg,abs_mul d,abs_of_nonneg p,← abs_mul,← abs_mul]
  exact add_le_add (div_le_self (abs_nonneg _) (h.trans (le_abs_self _)))
    ((div_le_self (by positivity) ((one_le_mul_of_one_le_of_one_le h j).trans
      (le_abs_self _))).trans (mul_le_of_le_one_left (abs_nonneg _) q))

lemma shift_bound (cap : P.d ≤ D) (hx : x ∈ widths D) (hy : y ∈ widths D)
    (u : 0 ≤ t) (v : 0 ≤ r) (b : ∀ᵐ z ∂P.env, 0 ≤ Z z) :
    ∀ᵐ z ∂P.env, |P.iterate x t Z z - P.iterate y r Z z| ≤
      |((priceBound D 1 * |x-y|) • sumAt true Z) z| + |t-r| * |cross Z Z (split z)| := by
  have dp := P.dp.trans_le cap
  have q : 1 ≤ P.d*(1-P.s*y) := by
    have k := (purePower_bound P.hd cap P.hs P.eq hy (le_refl 2)).1
    linarith only [k,P.hd]
  filter_upwards [P.sums_nn b] with z a
  have k := zero_lt_one.trans_le q
  have l := P.jet_lip cap hy hx 0 (split z).1
  rw [jet_zero,jet_zero] at l
  have g := price_change (c := P.gain x (split z).1) (d := P.gain y (split z).1)
    (a true (split z).1.1) (a false (split z).1.2.1) (by unfold gain; positivity)
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ q)) u v
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg
    (show 0 ≤ priceBound D 1 * |x-y| by unfold priceBound; positivity)]
  exact g.trans (add_le_add (mul_le_mul_of_nonneg_right l (abs_nonneg _)) le_rfl)

lemma compare {j : ℕ} (cap : P.d ≤ D) (hx : x ∈ widths D) (hy : y ∈ widths D)
    (u : 0 ≤ t) (v : 0 ≤ r) (m : Measurable Y) (n : Measurable Z)
    (a : ∀ᵐ z ∂P.env, 0 ≤ Y z) (b : ∀ᵐ z ∂P.env, 0 ≤ Z z)
    (z : (∫ w, (Y-Z) w ∂P.env) = 0)
    (X : Y =ᵐ[P.env] P.iterate x t Y) (W : Z =ᵐ[P.env] P.iterate y r Z)
    (f : MemLp Y (2*(2*j+2) : ℕ) P.env) (g : MemLp Z (2*(2*j+2) : ℕ) P.env) :
    let p := 2*j+2
    let N := fun U => lpNorm U p P.env
    let K := budget D (2*p) p + 1
    N (Y-Z) ≤ N (update (P.gain x) (Y-Z) ∘ split) +
      t * (K * (lpNorm Y (2*p : ℕ) P.env^2 * N (Y-Z))) +
      (priceBound D 1 * |x-y| * ((sideCost D true p + 1) * N Z) +
        |t-r| * (K * (lpNorm Z (2*p : ℕ) P.env^2 * N Z))) := by
  intro p N K
  have dp := P.dp.trans_le cap
  have q : 1 ≤ P.d*(1-P.s*x) := by
    have k := (purePower_bound P.hd cap P.hs P.eq hx (le_refl 2)).1
    linarith only [k,P.hd]
  have hp : 1 ≤ p := by unfold p; omega
  have hp' : (1:ENNReal) ≤ p := by exact_mod_cast hp
  have l : (p:ENNReal) ≤ (2*p : ℕ) := by exact_mod_cast (by omega : p ≤ 2*p)
  have Zp := g.mono_exponent l
  have sub := (f.mono_exponent l).sub Zp
  have c := P.cross_norm cap hp m (m.sub n) f sub
  have d := P.cross_norm cap hp n n g Zp
  have s := P.sum_norm cap hp true n Zp
  have e := (update_mem P.law (m.sub n) z (j := j) sub (P.gain x)
    (P.coefficient q _).int (lower_term cap q j).1).comp_measurePreserving (root P.law)
  let L := P.iterate x t Y - P.iterate x t Z
  let R := P.iterate x t Z - P.iterate y r Z
  have ml : Measurable L := (P.iterate_meas m).sub (P.iterate_meas n)
  have mr : Measurable R := (P.iterate_meas n).sub (P.iterate_meas n)
  have A := P.iteration_bound q u a b
  have B := P.shift_bound cap hx hy u v b
  have i : MemLp L p P.env := (e.norm.add (c.1.norm.const_smul t)).mono
    ml.aestronglyMeasurable (A.mono fun _ h => h.trans (le_abs_self _))
  have left := P.two_terms hp' ml e c.1 u A
  have right := P.two_terms hp' mr (s.1.const_smul (priceBound D 1 * |x-y|)) d.1 (abs_nonneg _) B
  rw [lpNorm_const_smul,coe_nnNorm,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ priceBound D 1 * |x-y| by unfold priceBound; positivity)] at right
  have E : Y-Z =ᵐ[P.env] L+R := by
    filter_upwards [X,W] with w h k
    simp only [L,R,Pi.sub_apply,Pi.add_apply,h,k]
    abel
  have H : N (Y-Z) = N (L+R) := congrArg ENNReal.toReal (eLpNorm_congr_ae E)
  apply H.trans_le
  refine (lpNorm_add_le i hp').trans (add_le_add (left.trans ?_) (right.trans ?_))
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left c.2 u)
  · exact add_le_add (mul_le_mul_of_nonneg_left s.2 (by unfold priceBound; positivity))
      (mul_le_mul_of_nonneg_left d.2 (abs_nonneg _))

end SparseLaw.Slightly.ConditionalJet.Parameters
