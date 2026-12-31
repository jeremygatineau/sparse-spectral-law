module

public import SparseLaw.Flow.Duplicate
public import SparseLaw.Flow.TriangleField
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Amplification on a three-edge star

A gap in the occupancy bounds the smaller product and gives a gap in raw
products. Two such gaps survive adding the monomer terms on the star. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace SparseLaw.Flow
open Stationary.Tree
variable {a b d δ q r η l u : ℝ}

lemma product_gap (hd : 0 < d) (ht : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a/(d+a)+δ ≤ b/(d+b)) : a ≤ d/δ ∧ a+d*δ ≤ b := by
  have da := add_pos_of_pos_of_nonneg hd ha
  have db := add_pos_of_pos_of_nonneg hd hb
  have k := (le_div_iff₀ db).mp h
  have e : a*(d+b)+δ*((d+a)*(d+b)) ≤ b*(d+a) := by
    have := mul_le_mul_of_nonneg_right k da.le
    rw [add_mul,add_mul,mul_right_comm (a / (d+a)), div_mul_cancel₀ _ da.ne'] at this
    linarith
  constructor
  · have t : a/(d+a)+δ ≤ 1 := h.trans ((div_le_one db).mpr (by linarith))
    have := (div_le_iff₀ da).mp (show a/(d+a) ≤ 1-δ by linarith)
    rw [le_div_iff₀ ht]; nlinarith
  apply le_of_mul_le_mul_left _ hd
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul (show d ≤ d+a by linarith)
    (show d ≤ d+b by linarith) hd.le da.le) ht.le]

private lemma price_gap (hl : 0 < l) (hlq : l ≤ q) (hqu : q ≤ u)
    (hr : 0 < r) (hrq : r ≤ q) (ha : 0 ≤ a) (ht : 0 < δ) (hu : a+δ ≤ b)
    {K : ℝ} (hK : a+δ ≤ K) :
    l*δ/(u+K)^2 ≤ q/(q+a) - r/(r+b) := by
  have hq := hl.trans_le hlq
  have hp : 0 < b := by linarith
  have h : r/(r+b) ≤ q/(q+(a+δ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have e : q/(q+a) - q/(q+(a+δ)) = q*δ/((q+a)*(q+(a+δ))) := by field_simp; ring
  refine le_trans ?_ (sub_le_sub_left h _)
  rw [e]
  apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hlq ht.le) (by positivity)
  rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)

variable {D : ℝ≥0} {x y z : Env → ℝ} {w : Star}

def gapSet (D : ℝ≥0) (η δ l u : ℝ) (x y z : Env → ℝ) : Set Edge :=
  {e | occ D x e + δ ≤ occ D y e ∧ η*x e.1 ≤ δ/4 ∧ η*x e.2 ≤ δ/4 ∧
    z e.1 ∈ Icc l u ∧ z e.2 ∈ Icc l u}

lemma gapSet_meas (mx : Measurable x) (my : Measurable y) (mz : Measurable z) :
    MeasurableSet (gapSet D η δ l u x y z) := by
  simp only [gapSet, ofPred_and]
  exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
    ((measurableSet_le (by fun_prop) measurable_const).inter
      ((measurableSet_le (by fun_prop) measurable_const).inter
        (((mz.comp measurable_fst) measurableSet_Icc).inter ((mz.comp measurable_snd) measurableSet_Icc))))

private lemma diag_three (hd : 0 < (D:ℝ)) (h : w.1.1 = 2) (k : w.2.1 = 1) :
    diag D q η x w = D^2*q / ((D:ℝ)^2*q +
      (D*η+x (w.2.2 0))*(D*η+x (w.1.2 0)+x (w.1.2 1))) := by
  simp only [diag,input,h,k,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add]
  rw [show (D:ℝ)^2*q + (D*η+x (w.2.2 0))*(D*η+x (w.1.2 0)+x (w.1.2 1)) =
      (D:ℝ)^2*(q+(η+(x (w.1.2 0)+x (w.1.2 1))/D)*(η+x (w.2.2 0)/D)) by field_simp; ring]
  exact (mul_div_mul_left _ _ (pow_ne_zero 2 hd.ne')).symm

def diagGap (D : ℝ≥0) (l u δ : ℝ) :=
  ((D:ℝ)^2*l)*(D*δ)/((D:ℝ)^2*u + (2*D/δ+2*D*δ))^2

lemma diagGap_pos (hd : 0 < (D:ℝ)) (hl : 0 < l) (hu : 0 < u) (ht : 0 < δ) :
    0 < diagGap D l u δ := by unfold diagGap; positivity

lemma duplicate_gap {b B : ℝ} (hd : 0 < (D:ℝ)) (hl : 0 < l) (hlq : l ≤ q) (hqu : q ≤ u)
    (hr : 0 < r) (hrq : r ≤ q) (ht : 0 < δ) (he : 0 < η) (he' : D*η^2 ≤ δ/4)
    (h : w ∈ twice (gapSet D η δ b B x y z))
    (hx : ∀ i, 0 ≤ x (w.1.2 i)) (hx' : 0 ≤ x (w.2.2 0))
    (hy : ∀ i, 0 ≤ y (w.1.2 i)) (hy' : 0 ≤ y (w.2.2 0)) :
    diagGap D l u δ ≤ diag D q η x w - diag D r η y w := by
  obtain ⟨h₁,h₂,⟨g,a,c,_⟩,⟨j,_,e,_⟩⟩ := h
  have A := product_gap hd ht (mul_nonneg hx' (hx 0)) (mul_nonneg hy' (hy 0)) g
  have B' := product_gap hd ht (mul_nonneg hx' (hx 1)) (mul_nonneg hy' (hy 1)) j
  dsimp only at a c e
  have err := mul_le_mul_of_nonneg_left (add_le_add (add_le_add he' a) (add_le_add c e)) hd.le
  rw [diag_three hd h₁ h₂,diag_three hd h₁ h₂]
  refine price_gap (by positivity : 0 < (D:ℝ)^2*l)
    (mul_le_mul_of_nonneg_left hlq (by positivity)) (mul_le_mul_of_nonneg_left hqu (by positivity))
    (by positivity) (mul_le_mul_of_nonneg_left hrq (by positivity))
    (mul_nonneg (by positivity) (by have := hx 0; have := hx 1; positivity))
    (mul_pos hd ht) ?_ ?_
  · have Y := mul_le_mul (show y (w.2.2 0) ≤ D*η+y (w.2.2 0) by nlinarith)
      (show y (w.1.2 0)+y (w.1.2 1) ≤ D*η+y (w.1.2 0)+y (w.1.2 1) by nlinarith)
      (add_nonneg (hy 0) (hy 1)) (by positivity)
    linarith only [Y,A.2,B'.2,err]
  · rw [mul_div_assoc]
    linarith only [A.1,B'.1,err]


/-- A bounded trial message away from zero gives an interior grouped triangle. -/
lemma duplicate_trial (S : Solution D q η z) (he : 0 < η) (he' : η ≤ 1)
    (hl : 0 < l) (hu : 0 < u) :
    let K := q + (1+(u+u)/D)*(1+u/D)
    let b := min (q/K) (l/D/K*l/D)
    ∀ᵐ w ∂roots D, w ∈ twice (gapSet D η δ l u x y z) →
      b ≤ (point D q η z w).1 ∧ b ≤ (point D q η z w).2 ∧ b ≤ rest (point D q η z w) := by
  have hd := S.hd
  have hq := S.hq
  let K := q + (1+(u+u)/D)*(1+u/D)
  have hK : 0 < K := by unfold K; positivity
  dsimp only
  filter_upwards [S.cavity,S.budget,S.inputs_ge] with w A B ⟨i,j⟩ h
  obtain ⟨n,m,⟨_,_,_,⟨a,c⟩,⟨f,g⟩⟩,⟨_,_,_,_,⟨v,t⟩⟩⟩ := h
  dsimp only at a c f g v t
  have U : input D η z w.1 ≤ 1+(u+u)/D := by
    simp only [input,n,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add]
    exact add_le_add he' (div_le_div_of_nonneg_right (add_le_add g t) hd.le)
  have V : input D η z w.2 ≤ 1+u/D ∧ l/D ≤ input D η z w.2 := by
    simp only [input,m,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add]
    exact ⟨add_le_add he' (div_le_div_of_nonneg_right c hd.le),
      le_add_of_nonneg_of_le he.le (div_le_div_of_nonneg_right a hd.le)⟩
  have G := add_le_add_right (mul_le_mul U V.1 (he.le.trans j) (by positivity)) q
  have P := add_pos hq (mul_pos (he.trans_le i) (he.trans_le j))
  have F : l/D/K ≤ full D q η z w := div_le_div₀ (he.le.trans j) V.2 P G
  have L (k : ℕ) (hk : k ∈ Finset.range w.1.1) (h : l ≤ z (w.1.2 k)) :
      l/D/K*l/D ≤ occ D z (cut w k) := by
    rw [(A k hk).2]
    exact div_le_div_of_nonneg_right (mul_le_mul F h hl.le (by exact (by positivity : 0 ≤ l/D/K).trans F)) hd.le
  have Z := L 0 (by simp [n]) f
  have O := L 1 (by simp [n]) v
  simp only [incident,n,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add] at B
  have F0 := (by positivity : 0 ≤ l/D/K).trans F
  refine ⟨(min_le_left _ _).trans (div_le_div₀ hq.le le_rfl P G),?_,?_⟩
  · exact (min_le_right _ _).trans Z
  · refine (min_le_right _ _).trans ?_
    simp only [rest,point]; linarith [mul_nonneg he.le F0]

end SparseLaw.Flow
