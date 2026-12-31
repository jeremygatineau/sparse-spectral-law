module

public import SparseLaw.MessageLaw.Finite

@[expose] public section


/-! # Bernoulli sums of finite laws -/

noncomputable section
namespace SparseLaw.MessageLaw
open Finset

namespace FiniteLaw

/-- Addition of independent nonnegative random variables. -/
instance : Add FiniteLaw := ⟨fun P Q => P.pair Q (· + ·) fun _ _ => add_nonneg⟩
instance : Zero FiniteLaw := ⟨atom 0 le_rfl⟩

lemma E_add (P Q : FiniteLaw) (f : ℝ → ℝ) :
    (P+Q).E f = P.E (fun x => Q.E (fun y => f (x+y))) := rfl

@[simp] lemma E_zero (f : ℝ → ℝ) : (0 : FiniteLaw).E f = f 0 := rfl

@[simp] lemma E_atom (x : ℝ) (hx : 0 ≤ x) (f : ℝ → ℝ) : (atom x hx).E f = f x := rfl

lemma E_map (P : FiniteLaw) (F : ℝ → ℝ) (h : ∀ x, 0 ≤ x → 0 ≤ F x) (f : ℝ → ℝ) :
    (P.map F h).E f = P.E (fun x => f (F x)) := rfl

lemma E_mix (P Q : FiniteLaw) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (f : ℝ → ℝ) :
    (P.mix Q s hs).E f = (1-s)*P.E f + s*Q.E f := rfl

instance : AddCommMonoid FiniteLaw where
  add_assoc P Q R := by ext f; simp only [E_add, add_assoc]
  zero_add P := by ext f; simp only [E_add, E_zero, zero_add]
  add_zero P := by ext f; simp only [E_add, E_zero, add_zero]
  add_comm P Q := by
    ext f
    simp only [E_add]
    rw [P.swap Q (fun x y => f (x + y))]
    simp only [add_comm]
  nsmul := nsmulRec

def empirical {n : ℕ} (x : Fin n → ℝ) (hn : 0 < n) (hx : ∀ i, 0 ≤ x i) : FiniteLaw :=
  of (fun _ => 1/(n:ℝ)) x (fun _ => by positivity)
    (by simp [show (n:ℝ) ≠ 0 by positivity]) hx

lemma E_empirical {n : ℕ} (x : Fin n → ℝ) (hn : 0 < n) (hx : ∀ i, 0 ≤ x i)
    (f : ℝ → ℝ) :
    (empirical x hn hx).E f = (∑ i, f (x i))/n := by
  simp [empirical, of, ← mul_sum, div_eq_inv_mul]

end FiniteLaw

/-- A list of `n` independent slots, each kept with probability `d/n`.
The shift is added once. -/
structure ListParams (n : ℕ) where
  d : ℝ
  v : ℝ
  hd : 0 < d
  hn : d ≤ n
  hv : 0 ≤ v

namespace ListParams
open FiniteLaw
variable {n : ℕ} (L : ListParams n)

include L in
lemma pos : 0 < n := by exact_mod_cast L.hd.trans_le L.hn

lemma prob : L.d/n ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg L.hd.le (Nat.cast_nonneg _), (div_le_one (L.hd.trans_le L.hn)).mpr L.hn⟩

def slot (P : FiniteLaw) : FiniteLaw :=
  FiniteLaw.mix 0 (P.map (· / L.d) fun _ hx => div_nonneg hx L.hd.le) (L.d/n) L.prob

def list (X : Fin n → FiniteLaw) : FiniteLaw :=
  atom L.v L.hv + ∑ i, L.slot (X i)

def without (X : Fin n → FiniteLaw) (i : Fin n) : FiniteLaw :=
  atom L.v L.hv + ∑ j ∈ univ.erase i, L.slot (X j)

lemma E_slot (P : FiniteLaw) (f : ℝ → ℝ) :
    (L.slot P).E f = (1-L.d/n)*f 0 + (L.d/n)*P.E (fun x => f (x/L.d)) := rfl

lemma split (X : Fin n → FiniteLaw) (i : Fin n) :
    L.list X = L.without X i + L.slot (X i) := by
  unfold list without
  rw [add_assoc, sum_erase_add _ _ (mem_univ i)]

lemma E_split (X : Fin n → FiniteLaw) (i : Fin n) (f : ℝ → ℝ) :
    (L.list X).E f = (1-L.d/n)*(L.without X i).E f +
      (L.d/n)*(L.without X i).E (fun s => (X i).E (fun x => f (s + x/L.d))) := by
  rw [L.split X i, E_add]
  simp only [E_slot, add_zero, FiniteLaw.add, FiniteLaw.mul]

def blend (P : FiniteLaw) (X : Fin n → FiniteLaw) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    FiniteLaw := L.list (fun i => P.mix (X i) s hs)

end ListParams
end SparseLaw.MessageLaw
