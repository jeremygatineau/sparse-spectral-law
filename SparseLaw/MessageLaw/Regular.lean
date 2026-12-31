module

public import SparseLaw.MessageLaw.Kernel
public import SparseLaw.MessageLaw.Distance

@[expose] public section


/-! # Uniform data for the response operator

All constants are independent of the dimension, price and regularization
width. A positive amount of mass in a distant interval will be requested
only after the curvature weight has been fixed. -/

noncomputable section
namespace SparseLaw.MessageLaw
open Loss (ind)

structure Bounds where
  d : ℝ
  l : ℝ
  c : ℝ
  e : ℝ
  M : ℝ
  hd : 1 < d
  hl : 1 / d < l
  hl' : l < 1
  hc : 0 < c
  hc' : c ≤ 1
  he : 0 ≤ e
  he' : e < 1 / d
  hM : 1 ≤ M

namespace Bounds
variable (D : Bounds)
lemma dp : 0 < D.d := zero_lt_one.trans D.hd
lemma lp : 0 < D.l := (one_div_pos.mpr D.dp).trans D.hl
lemma Mp : 0 < D.M := zero_lt_one.trans_le D.hM
lemma gain : 1 < D.d*D.l := by rw [mul_comm]; exact (div_lt_iff₀ D.dp).mp D.hl
lemma loss : D.e < D.d*D.l^2 := by
  rw [sq, ← mul_assoc]
  exact (D.he'.trans D.hl).trans (lt_mul_of_one_lt_left D.lp D.gain)

structure Mark (P : FiniteLaw) : Prop where
  lower : D.c ≤ P.E id
  upper : P.E id ≤ D.M
  second : P.E (fun x => x^2) ≤ D.M

structure Input (S : FiniteLaw) : Prop where
  mean : S.E id ≤ D.M
  second : S.E (fun x => x^2) ≤ D.M
  fourth : S.E (fun x => x^4) ≤ D.M
  small : S.E (fun x => ind (x ≤ D.c)) ≤ D.e

/-- The two list laws may be different at each invocation. -/
structure Row (q : ℝ) (P S U : FiniteLaw) : Prop where
  low : D.l ≤ q
  high : q ≤ 1
  mark : D.Mark P
  left : D.Input S
  right : D.Input U

end Bounds

def Large (T m : ℝ) (S : FiniteLaw) : Prop :=
  m ≤ S.E (fun x => ind (T ≤ x))

def Subinvariant (d q ε : ℝ) (P S U : FiniteLaw) : Prop :=
  ∀ t, 0 ≤ t → K d q S U (W d P) (W d P) t ≤ W d P t + ε

def weight (d : ℝ) (P : FiniteLaw) (δ c t : ℝ) :=
  W d P t / (t+δ) + c

def linear (t : ℝ) := 1+t

def value (d : ℝ) (P : FiniteLaw) (β t : ℝ) :=
  W d P t + β * linear t

end SparseLaw.MessageLaw
