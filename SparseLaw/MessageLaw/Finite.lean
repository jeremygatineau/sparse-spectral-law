module

public import SparseLaw.Tools.MarkProduct

@[expose] public section


/-! # Finite laws of nonnegative real variables

The label type of a finite law does not enter its expectations. This lets us
compare the empirical messages and a discretization of the tree on the same
test class, including after inserting a prescribed mark into one list. -/

noncomputable section
namespace SparseLaw.MessageLaw
open Finset

/-- A finite probability law on the nonnegative half-line. -/
@[ext] structure FiniteLaw where
  E : (ℝ → ℝ) → ℝ
  rep : ∃ (ι : Type) (_ : Fintype ι) (w x : ι → ℝ), (∀ i, 0 ≤ w i) ∧
    (∑ i, w i) = 1 ∧ (∀ i, 0 ≤ x i) ∧ ∀ f, E f = ∑ i, w i * f (x i)

namespace FiniteLaw

def of {ι : Type} [Fintype ι] (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : ∑ i, w i = 1) (hx : ∀ i, 0 ≤ x i) : FiniteLaw :=
  ⟨fun f => ∑ i, w i * f (x i), ι, inferInstance, w, x, hw, ht, hx, fun _ => rfl⟩

def atom (x : ℝ) (hx : 0 ≤ x) : FiniteLaw :=
  ⟨fun f => f x, Unit, inferInstance, fun _ => 1, fun _ => x,
    fun _ => zero_le_one, by simp, fun _ => hx, fun _ => by simp⟩

variable (P Q : FiniteLaw) {f g : ℝ → ℝ}

lemma mono (h : ∀ x, 0 ≤ x → f x ≤ g x) : P.E f ≤ P.E g := by
  obtain ⟨ι,_,w,x,hw,_,hx,r⟩ := P.rep
  rw [r, r]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _ (hx i)) (hw i)

lemma congr (h : ∀ x, 0 ≤ x → f x = g x) : P.E f = P.E g :=
  le_antisymm (P.mono fun x hx => (h x hx).le) (P.mono fun x hx => (h x hx).ge)

lemma const (c : ℝ) : P.E (fun _ => c) = c := by
  obtain ⟨ι,_,w,x,_,ht,_,r⟩ := P.rep
  rw [r, ← sum_mul, ht, one_mul]

lemma add (f g : ℝ → ℝ) : P.E (fun x => f x + g x) = P.E f + P.E g := by
  obtain ⟨ι,_,w,x,_,_,_,r⟩ := P.rep
  simp only [r, mul_add, sum_add_distrib]

lemma sub (f g : ℝ → ℝ) : P.E (fun x => f x - g x) = P.E f - P.E g := by
  obtain ⟨ι,_,w,x,_,_,_,r⟩ := P.rep
  simp only [r, mul_sub, sum_sub_distrib]

lemma mul (c : ℝ) (f : ℝ → ℝ) : P.E (fun x => c * f x) = c * P.E f := by
  obtain ⟨ι,_,w,x,_,_,_,r⟩ := P.rep
  simp only [r, mul_sum, mul_left_comm c]

lemma sum_eq {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ) :
    P.E (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, P.E (F i) := by
  obtain ⟨ι,_,w,x,_,_,_,r⟩ := P.rep
  simp only [r, mul_sum]
  exact sum_comm

lemma swap (F : ℝ → ℝ → ℝ) : P.E (fun x => Q.E (F x)) = Q.E (fun y => P.E (fun x => F x y)) := by
  obtain ⟨ι,_,w,x,_,_,_,r⟩ := P.rep
  simp only [r, sum_eq, mul]

lemma le {C : ℝ} (h : ∀ x, 0 ≤ x → f x ≤ C) : P.E f ≤ C :=
  (P.mono (g := fun _ => C) h).trans_eq (P.const C)

lemma nonneg (h : ∀ x, 0 ≤ x → 0 ≤ f x) : 0 ≤ P.E f :=
  (P.const 0).symm.trans_le (P.mono h)

lemma abs_le (h : ∀ x, 0 ≤ x → |f x| ≤ g x) : |P.E f| ≤ P.E g := by
  obtain ⟨ι,_,w,x,hw,_,hx,r⟩ := P.rep
  rw [r,r]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
    rw [abs_mul, abs_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_left (h _ (hx i)) (hw i))

lemma hasDeriv {F : ℝ → ℝ → ℝ} {D : ℝ → ℝ} {t : ℝ}
    (h : ∀ x, 0 ≤ x → HasDerivAt (fun u => F u x) (D x) t) :
    HasDerivAt (fun u => P.E (F u)) (P.E D) t := by
  obtain ⟨ι,_,w,x,_,_,hx,r⟩ := P.rep
  simp only [r]
  exact HasDerivAt.fun_sum fun i _ => (h _ (hx i)).const_mul _

/-- Apply a nonnegative function to two independent variables. -/
def pair (F : ℝ → ℝ → ℝ) (h : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ F x y) : FiniteLaw where
  E f := P.E (fun x => Q.E (fun y => f (F x y)))
  rep := by
    obtain ⟨ι,_,w,x,hw,ht,hx,r⟩ := P.rep
    obtain ⟨κ,_,v,y,hv,hu,hy,s⟩ := Q.rep
    refine ⟨ι × κ, inferInstance, fun i => w i.1 * v i.2, fun i => F (x i.1) (y i.2),
      fun i => mul_nonneg (hw _) (hv _), ?_, fun i => h _ _ (hx _) (hy _), fun f => ?_⟩
    · simp only [Fintype.sum_prod_type, ← mul_sum, hu, mul_one, ht]
    · simp only [r, s, Fintype.sum_prod_type, mul_sum, mul_assoc]

def map (F : ℝ → ℝ) (h : ∀ x, 0 ≤ x → 0 ≤ F x) : FiniteLaw :=
  P.pair (atom 0 le_rfl) (fun x _ => F x) (fun x _ hx _ => h x hx)

def mix (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : FiniteLaw where
  E f := (1-s)*P.E f + s*Q.E f
  rep := by
    obtain ⟨ι,_,w,x,hw,ht,hx,r⟩ := P.rep
    obtain ⟨κ,_,v,y,hv,hu,hy,t⟩ := Q.rep
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim (fun i => (1-s)*w i) (fun j => s*v j),
      Sum.elim x y, ?_, ?_, ?_, fun f => ?_⟩
    · exact Sum.rec (fun i => mul_nonneg (sub_nonneg.mpr hs.2) (hw _))
        (fun j => mul_nonneg hs.1 (hv _))
    · simp [Fintype.sum_sum_type, ← mul_sum, ht, hu]
    · exact Sum.rec hx hy
    · simp [Fintype.sum_sum_type, r, t, mul_sum, mul_assoc]

end FiniteLaw
end SparseLaw.MessageLaw
