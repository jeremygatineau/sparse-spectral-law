module

public import SparseLaw.MessageLaw.Control
public import SparseLaw.MessageLaw.Lists
public import SparseLaw.MessageLaw.Perturb

@[expose] public section


/-! # A neighborhood for the two empirical laws

The same bounds hold at every parameter of each one-list interpolation.
Thus the two response estimates may use different intermediate parameters. -/

noncomputable section
namespace SparseLaw.MessageLaw
open FiniteLaw

variable {n : ℕ}

/-- Nonnegative marks on a fixed set of labels. -/
structure Marks (n : ℕ) where
  X : Fin n → ℝ
  nn : ∀ i, 0 ≤ X i

namespace Marks

def law (X : Marks n) (L : ListParams n) := empirical X.X L.pos X.nn
def slots (X : Marks n) := fun i => atom (X.X i) (X.nn i)
def input (X : Marks n) (L : ListParams n) := L.list X.slots
def mix (X : Marks n) (L : ListParams n) (P : FiniteLaw) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :=
  L.blend P X.slots s hs

end Marks

def base (L : ListParams n) (P : FiniteLaw) : FiniteLaw := L.list (fun _ => P)



/-- A finite approximation of the tree at one fixed price. -/
structure Center (D : Bounds) (q : ℝ) (L : ListParams n) (P : FiniteLaw) (δ : ℝ) : Prop where
  degree : L.d = D.d
  width : L.v ≤ 1
  low : D.l ≤ q
  high : q ≤ 1
  mark : D.Mark P
  input : D.Input (base L P)
  residual : disc (update q (D.lp.trans_le low) (base L P) (base L P)) P ≤ δ

/-- A single marginal stays in the permitted region all along the interpolation. -/
structure Near (D : Bounds) (H m : ℝ) (L : ListParams n) (P : FiniteLaw)
    (δ : ℝ) (X : Marks n) : Prop where
  second : (X.law L).E (fun x => x^2) ≤ D.M
  path : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1),
    D.Input (X.mix L P s hs) ∧ Large H m (X.mix L P s hs) ∧
      disc (base L P) (X.mix L P s hs) ≤ δ

/-- The residual of one empirical equation, in the smooth test distance. -/
def err (L : ListParams n) (q : ℝ) (hq : 0 < q) (X Y : Marks n) :=
  disc (X.law L) (update q hq (X.input L) (Y.input L))

end SparseLaw.MessageLaw
