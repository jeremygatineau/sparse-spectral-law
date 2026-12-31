module

public import SparseLaw.Slope.TaylorLawContrast

@[expose] public section


/-! # Mixed operators read on finite probability contrasts

The speed index counts individual derivatives. Each law index counts
the primitive orders consumed by that mark, starting at two. -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Nodes
open Weak

abbrev Slots := List (ℕ × LogPair)
def used (s : Slots) := (s.map fun p => p.1+2).sum
def size (s : Slots) := (s.map fun p => ‖p.2.delta p.1‖).prod

lemma size_nn (s : Slots) : 0 ≤ size s := by
  induction s with
  | nil => simp [size]
  | cons p s h => exact mul_nonneg (norm_nonneg _) h

def Good (M : ℝ) (k : ℕ) (S : Set ℝ) (P : ℝ → LogProb) :=
  ∀ (a : ℝ) (xs : List ℝ) (x : ℝ), xs.length < k → Valid S (a::xs) x →
    ‖dd (a::xs) (fun z => markLaw (2*xs.length) (P z)) x‖ ≤ M

variable {S T : Set ℝ} {M C t : ℝ} {k n r : ℕ} {P : ℝ → LogProb}

lemma Good.lower (h : Good M k S P) (a : r ≤ k) (b : T ⊆ S) : Good M r T P :=
  fun _ _ _ p v => h _ _ _ (lt_of_lt_of_le p a) (v.mono b)

lemma Good.blend (h : Good M k S P) (Q : LogProb) (p : t ∈ Icc (0:ℝ) 1) :
    Good M k S (fun x => Q.blend (P x) t) := by
  intro a xs x l v
  simp_rw [mark_blend _ _ _ p]
  simp only [dd_add,dd_const (by simp : a::xs ≠ []),dd_smul,zero_add,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg p.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) p.2).trans (h _ _ _ l v)

lemma LogProb_eq {P Q : LogProb} (h : P.law = Q.law) : P = Q := by
  cases P; cases Q; congr

@[simp] lemma blend_zero (P Q : LogProb) : P.blend Q 0 = P := by
  apply LogProb_eq
  rw [P.blend_law Q (left_mem_Icc.mpr zero_le_one)]
  simp

@[simp] lemma blend_one (P Q : LogProb) : P.blend Q 1 = Q := by
  apply LogProb_eq
  rw [P.blend_law Q (right_mem_Icc.mpr zero_le_one)]
  simp

abbrev Read := ℕ → ℝ → LogProb → List LogPair → ℝ

structure Mixed (J : Read) (N : ℕ) (I : Set ℝ) (C : ℝ) : Prop where
  bound : ∀ (a : ℕ) x, x ∈ I → ∀ P s, 1 ≤ a+used s → a+used s ≤ N →
    |J a x P (s.map Prod.snd)| ≤ C * size s
  price : ∀ (a : ℕ) x, x ∈ I → ∀ P (ps : List LogPair), a+2*ps.length < N →
    HasDerivAt (fun z => J a z P ps) (J (a+1) x P ps) x
  insert : ∀ (a : ℕ) x, x ∈ I → ∀ (U V : LogProb) (ps : List LogPair), a+2*ps.length+2 ≤ N →
    ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun u => J a x (U.blend V u) ps)
      (J a x (U.blend V t) (U.pair V::ps)) (Icc 0 1) t
  affine : ∀ (a : ℕ) x, x ∈ I → ∀ P (ps : List LogPair), a+2*ps.length+2 ≤ N →
    ∃ g : LogProb → ℝ, AffineRead g ∧ ∀ U V, J a x P (U.pair V::ps) = g V - g U

lemma used_lower (s : Slots) : 2 * (s.map Prod.snd).length ≤ used s := by
  unfold used
  induction s with
  | nil => simp
  | cons u s ih => simp only [List.map_cons,List.length_cons,List.sum_cons]; omega

structure Axis (I S : Set ℝ) where
  val : ℝ → ℝ
  inside : MapsTo val S I
  scale : ℝ
  small : |scale| ≤ 1
  step : ∀ x ∈ S, ∀ y ∈ S, val y-val x = scale*(y-x)

def Axis.freeze {I : Set ℝ} (X : Axis I S) {a : ℝ} (h : a ∈ S) : Axis I (S \ {a}) :=
  ⟨fun _ => X.val a,fun _ _ => X.inside h,0,by simp,by simp⟩

def Axis.between {I : Set ℝ} (X : Axis I S) (c : Convex ℝ I) {a : ℝ} (h : a ∈ S)
    (p : t ∈ Icc (0:ℝ) 1) : Axis I (S \ {a}) where
  val y := X.val a + t*(X.val y-X.val a)
  inside := by
    intro y q
    have e := c (X.inside h) (X.inside q.1) (sub_nonneg.mpr p.2) p.1 (sub_add_cancel 1 t)
    simpa only [smul_eq_mul,show (1-t)*X.val a+t*X.val y = X.val a+t*(X.val y-X.val a) by ring] using e
  scale := t*X.scale
  small := by rw [abs_mul,abs_of_nonneg p.1]; exact (mul_le_of_le_one_left (abs_nonneg _) p.2).trans X.small
  step := by
    intro x h y l
    rw [add_sub_add_left_eq_sub,← mul_sub,sub_sub_sub_cancel_right,X.step x h.1 y l.1,mul_assoc]

end SparseLaw.Slope.LogInsert.Nodes
