module

public import SparseLaw.Slope.TaylorLawRead

@[expose] public section


/-! # Extracting the unique highest-order input difference -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Nodes
open Weak
variable {S T I : Set ℝ} {J : Read} {N a k : ℕ} {M C D x z : ℝ}
    {P Q : ℝ → LogProb} {s : Slots} {xs : List ℝ}

def Controls (J : Read) (N : ℕ) (I : Set ℝ) (k : ℕ) (M D : ℝ) :=
  ∀ {S : Set ℝ} (X : Axis I S) (P : ℝ → LogProb) (xs : List ℝ) (x : ℝ),
    xs.length ≤ k → Valid S xs x → Good M xs.length S P →
    ∀ (a : ℕ) (s : Slots), 1 ≤ a+used s+2*xs.length → a+used s+2*xs.length ≤ N →
      |dd xs (fun y => J a (X.val y) (P y) (s.map Prod.snd)) x| ≤ D * size s

def extra (J : Read) (a : ℕ) (X : ℝ → ℝ) (Q P : ℝ → LogProb) (s : Slots)
    (z y w : ℝ) :=
  (w-z)⁻¹ * J a (X y) (Q y) ((P z).pair (P w)::s.map Prod.snd)

lemma extra_value (h : Mixed J N I C) (X : Axis I S) (Q P : ℝ → LogProb)
    (s : Slots) (l : a+used s+2 ≤ N) (w z : ℝ) (zs : List ℝ)
    {c : ℝ} {U V : LogProb}
    (e : ∀ g, AffineRead g → dd (z::zs) (fun y => g (P y)) w = c*(g V-g U))
    (y : ℝ) (p : y ∈ S) :
    dd zs (extra J a X.val Q P s z y) w =
      c • J a (X.val y) (Q y) (U.pair V::s.map Prod.snd) := by
  obtain ⟨g,b,d⟩ := h.affine a _ (X.inside p) (Q y) (s.map Prod.snd)
    (by have := used_lower s; omega)
  have r : extra J a X.val Q P s z y = slope (fun u => g (P u)) z := by
    funext u
    rw [extra,d,slope_def_module]
    rfl
  rw [r,d]
  exact e g b

lemma extra_bound (h : Mixed J N I C) (u : Controls J N I k M D) (d : 0 ≤ D)
    (X : Axis I S) (q : Good M k S Q) (p : Good M (xs.length+1) T P)
    (l : a+used s+2*(xs.length+1)+2*k ≤ N)
    (v : Valid T (z::xs) x) {ys : List ℝ} {y : ℝ} (r : ys.length ≤ k) (w : Valid S ys y) :
    ‖dd ys (fun t => dd xs (extra J a X.val Q P s z t) x) y‖ ≤ D * M * size s := by
  obtain ⟨c,U,V,b,e,g⟩ := contrast P z xs x
  let i := 2*xs.length
  have t := p z xs x (by omega) v
  rw [g,norm_smul,Real.norm_of_nonneg b] at t
  have j := u X Q ys y r w (q.lower r le_rfl) a ((i,U.pair V)::s)
    (by simp [used]; omega) (by simp only [used,List.map_cons,List.sum_cons] at *; unfold i; omega)
  rw [dd_congr w (extra_value h X Q P s (by omega) x z xs e),dd_smul,norm_smul,
    Real.norm_of_nonneg b,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left j b).trans ?_
  change c * (D * (‖(U.pair V).delta i‖ * size s)) ≤ _
  rw [show c * (D * (‖(U.pair V).delta i‖ * size s)) =
    D * (c * ‖(U.pair V).delta i‖) * size s by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t d) (size_nn _)

theorem diagonal_error (h : Mixed J N I C) (u : Controls J N I k M D) (d : 0 ≤ D)
    (X : Axis I (S \ {z})) (q : Good M k (S \ {z}) Q) (p : Good M k S P)
    (l : a+used s+2*(k+1) ≤ N) (v : Valid S (z::xs) x) (r : xs.length ≤ k) :
    ‖dd xs (fun y => extra J a X.val Q P s z y y) x -
      dd xs (extra J a X.val Q P s z x) x‖ ≤ xs.length * (D*M*size s) := by
  refine diagonal v.2 _ ?_ (le_refl _)
  intro ys zs t b y w j e
  have m : 0 < ys.length := List.length_pos_iff.mpr t
  have U : Controls J N I ys.length M D :=
    fun Y H us t l => u Y H us t (by omega)
  exact extra_bound h U d X (q.lower (by omega) le_rfl) (p.lower (by omega) le_rfl)
    (by omega) ⟨v.1,e⟩ le_rfl j

end SparseLaw.Slope.LogInsert.Nodes
