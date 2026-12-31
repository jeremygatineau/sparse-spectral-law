module

public import SparseLaw.Slope.TaylorLawDiagonal

@[expose] public section


/-! # Separate the speed motion and the law segment after one anchor -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Nodes
open Weak
variable {S I : Set ℝ} {J : Read} {N a k : ℕ} {M C D x z : ℝ}
    {P : ℝ → LogProb} {s : Slots} {xs : List ℝ}

def alongPrice (J : Read) (a : ℕ) (X : ℝ → ℝ) (P : ℝ → LogProb) (s : Slots)
    (z t y : ℝ) :=
  (y-z)⁻¹ * J a (X z+t*(X y-X z)) (P y) (s.map Prod.snd)

def alongLaw (J : Read) (a : ℕ) (X : ℝ → ℝ) (P : ℝ → LogProb) (s : Slots)
    (z t y : ℝ) :=
  (y-z)⁻¹ * J a (X z) ((P z).blend (P y) t) (s.map Prod.snd)

lemma split (J : Read) (a : ℕ) (X : ℝ → ℝ) (P : ℝ → LogProb) (s : Slots)
    (z x : ℝ) (xs : List ℝ) :
    dd (z::xs) (fun y => J a (X y) (P y) (s.map Prod.snd)) x =
      (dd xs (alongPrice J a X P s z 1) x - dd xs (alongPrice J a X P s z 0) x) +
      (dd xs (alongLaw J a X P s z 1) x - dd xs (alongLaw J a X P s z 0) x) := by
  have e : slope (fun y => J a (X y) (P y) (s.map Prod.snd)) z = fun y =>
      (alongPrice J a X P s z 1 y - alongPrice J a X P s z 0 y) +
      (alongLaw J a X P s z 1 y - alongLaw J a X P s z 0 y) := by
    funext y
    simp only [slope_def_field,alongPrice,alongLaw,one_mul,zero_mul,add_zero,add_sub_cancel,
      blend_one,blend_zero,div_eq_inv_mul]
    ring
  rw [dd_cons,e,dd_add,dd_sub,dd_sub]

lemma travel_bound {F G : ℝ → ℝ} {B : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt F (G t) (Icc 0 1) t)
    (b : ∀ t ∈ Icc (0:ℝ) 1, ‖G t‖ ≤ B) : |F 1 - F 0| ≤ B := by
  simpa using norm_image_sub_le_of_norm_deriv_le_segment' h
    (fun t p => b t (Ico_subset_Icc_self p)) 1 (right_mem_Icc.mpr zero_le_one)

lemma price_bound (h : Mixed J N I C) (u : Controls J N I k M D)
    (c : Convex ℝ I) (X : Axis I S) (p : Good M k S P)
    (l : a+used s+2*(xs.length+1) ≤ N) (v : Valid S (z::xs) x) (r : xs.length ≤ k) :
    |dd xs (alongPrice J a X.val P s z 1) x - dd xs (alongPrice J a X.val P s z 0) x| ≤
      D*size s := by
  let G := fun t y => X.scale • J (a+1) (X.val z+t*(X.val y-X.val z)) (P y) (s.map Prod.snd)
  apply travel_bound (F := fun t => dd xs (alongPrice J a X.val P s z t) x) (G := fun t => dd xs (G t) x)
  · intro t j
    refine dd_deriv v.2 (f := alongPrice J a X.val P s z) (g := G) ?_
    intro y b
    have d : HasDerivAt (fun w => X.val z+w*(X.val y-X.val z)) (X.val y-X.val z) t := by
      simpa using ((hasDerivAt_id' t).mul_const (X.val y-X.val z)).const_add (X.val z)
    have e := h.price a _ ((X.between c v.1 j).inside b) (P y) (s.map Prod.snd)
      (by have := used_lower s; omega)
    refine (((e.comp t d).const_mul (y-z)⁻¹).congr_deriv ?_).hasDerivWithinAt
    change (y-z)⁻¹ * (_ * (X.val y-X.val z)) = X.scale * _
    have ne := sub_ne_zero.mpr (show y ≠ z from b.2)
    simp only [Axis.between]
    rw [X.step z v.1 y b.1]
    field_simp
  intro t j
  have b := u (X.between c v.1 j) P xs x r v.2 (p.lower r sdiff_subset) (a+1) s
    (by omega) (by omega)
  unfold G
  simp only [dd_smul,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) X.small).trans b

def alongD (J : Read) (a : ℕ) (X : ℝ → ℝ) (P : ℝ → LogProb) (s : Slots)
    (z t y w : ℝ) :=
  extra J a (fun _ => X z) (fun b => (P z).blend (P b) t) P s z y w

lemma law_deriv (h : Mixed J N I C) (X : Axis I S)
    (l : a+used s+2 ≤ N) (v : Valid S (z::xs) x) (t : ℝ) (j : t ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun u => dd xs (alongLaw J a X.val P s z u) x)
      (dd xs (fun y => alongD J a X.val P s z t y y) x) (Icc 0 1) t := by
  refine dd_deriv v.2 (f := alongLaw J a X.val P s z)
    (g := fun u y => alongD J a X.val P s z u y y) ?_
  intro y _
  exact (h.insert a _ (X.inside v.1) (P z) (P y) (s.map Prod.snd)
    (by have := used_lower s; omega) t j).const_mul (y-z)⁻¹

lemma law_error (h : Mixed J N I C) (u : Controls J N I k M D) (d : 0 ≤ D)
    (X : Axis I S) (p : Good M k S P)
    (l : a+used s+2*(k+1) ≤ N) (v : Valid S (z::xs) x) (r : xs.length ≤ k)
    (t : ℝ) (j : t ∈ Icc (0:ℝ) 1) :
    ‖dd xs (fun y => alongD J a X.val P s z t y y) x -
      dd xs (alongD J a X.val P s z t x) x‖ ≤ xs.length * (D*M*size s) :=
  diagonal_error h u d (X.freeze v.1) ((p.blend (P z) j).lower le_rfl sdiff_subset) p l v r

end SparseLaw.Slope.LogInsert.Nodes
