module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import SparseLaw.MessageLaw.Finite

@[expose] public section


/-! # Smooth tests of nonnegative messages

A test carries its two derivatives on the closed half-line. They need only
exist pointwise. The derivative of the test, rather than its constant of
integration, enters both estimates on the response to a new child. -/

noncomputable section
namespace SparseLaw.MessageLaw

/-- A real function and its first two derivatives at nonnegative arguments. -/
structure Jet where
  val : ℝ → ℝ
  slope : ℝ → ℝ
  curv : ℝ → ℝ
  first : ∀ x : ℝ, 0 ≤ x → HasDerivAt val (slope x) x
  second : ∀ x : ℝ, 0 ≤ x → HasDerivAt slope (curv x) x

namespace Jet

def Controls (J : Jet) (u w : ℝ → ℝ) : Prop :=
  ∀ x, 0 ≤ x → |J.slope x| ≤ u x ∧ |J.curv x| ≤ w x

def Bound (J : Jet) (C : ℝ) : Prop :=
  J.Controls (fun x => C*(1+x)) (fun _ => C)

def plain : Jet := ⟨id, fun _ => 1, fun _ => 0, fun x _ => hasDerivAt_id x,
  fun x _ => hasDerivAt_const x _⟩

def const (c : ℝ) : Jet := ⟨fun _ => c, fun _ => 0, fun _ => 0, fun x _ => hasDerivAt_const x _,
  fun x _ => hasDerivAt_const x _⟩

def sub (J K : Jet) : Jet where
  val x := J.val x - K.val x
  slope x := J.slope x - K.slope x
  curv x := J.curv x - K.curv x
  first x hx := (J.first x hx).sub (K.first x hx)
  second x hx := (J.second x hx).sub (K.second x hx)

def scale (c : ℝ) (J : Jet) : Jet where
  val x := c * J.val x
  slope x := c * J.slope x
  curv x := c * J.curv x
  first x hx := (J.first x hx).const_mul _
  second x hx := (J.second x hx).const_mul _

/-- Take an expectation of tests under a fixed law. The tests need only be
defined by the specified formulas on the nonnegative support of the law. -/
def avg (P : FiniteLaw) (F : ℝ → Jet) : Jet where
  val x := P.E (fun a => (F a).val x)
  slope x := P.E (fun a => (F a).slope x)
  curv x := P.E (fun a => (F a).curv x)
  first x hx := P.hasDeriv (F := fun u a => (F a).val u) fun a _ => (F a).first x hx
  second x hx := P.hasDeriv (F := fun u a => (F a).slope u) fun a _ => (F a).second x hx

/-- Chain rule for a nonnegative inner function. -/
def comp (J K : Jet) (hK : ∀ x, 0 ≤ x → 0 ≤ K.val x) : Jet where
  val x := J.val (K.val x)
  slope x := J.slope (K.val x) * K.slope x
  curv x := J.curv (K.val x) * K.slope x^2 + J.slope (K.val x) * K.curv x
  first x hx := (J.first _ (hK x hx)).comp x (K.first x hx)
  second x hx := by
    convert ((J.second _ (hK x hx)).comp x (K.first x hx)).mul (K.second x hx) using 1
    · rfl
    · simp only [Function.comp_apply, sq, mul_assoc]

/-- Inserting a mark into a list with current sum `s`. -/
def insert (s d : ℝ) : Jet where
  val x := s + x / d
  slope _ := 1/d
  curv _ := 0
  first x _ := ((hasDerivAt_id' x).div_const d).const_add s
  second x _ := hasDerivAt_const x _

lemma plain_bound : plain.Bound 1 := by
  intro x hx
  simp [plain,hx]

lemma controls_plain {J : Jet} {u w : ℝ → ℝ} {C : ℝ} (h : J.Controls u w)
    (hu : ∀ x, 0 ≤ x → u x ≤ C*(1+x)) (hw : ∀ x, 0 ≤ x → w x ≤ C) :
    J.Bound C := fun x hx => ⟨(h x hx).1.trans (hu x hx), (h x hx).2.trans (hw x hx)⟩

end Jet
end SparseLaw.MessageLaw
