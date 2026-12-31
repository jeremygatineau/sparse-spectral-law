module

public import SparseLaw.MessageLaw.Regular
public import SparseLaw.MessageLaw.Response

@[expose] public section


/-! # A common test class for all intermediate list laws -/

noncomputable section
namespace SparseLaw.MessageLaw

/-- At every price and width the same constants work for all pairs of lists. -/
structure Control (D : Bounds) (H m : ℝ) where
  ε : ℝ
  η : ℝ
  ρ : ℝ
  lo : ℝ
  hi : ℝ
  u : FiniteLaw → ℝ → ℝ
  w : FiniteLaw → ℝ → ℝ
  εpos : 0 < ε
  ρpos : 0 < ρ
  ρlt : ρ < 1
  lopos : 0 < lo
  hipos : 0 < hi
  envelope : ∀ {P : FiniteLaw}, D.Mark P → Envelopes (u P) (w P) lo hi
  lip : ∀ {P : FiniteLaw}, D.Mark P → ∀ x y, 0 ≤ x → 0 ≤ y →
    |w P x - w P y| ≤ hi * |x-y|
  fourth : ∀ {q : ℝ} {P S U : FiniteLaw}, D.Row q P S U →
    Subinvariant D.d q ε P S U → ∀ t, 0 ≤ t → K₂ D.d q S U (w P) t ≤ ρ * w P t
  response : ∀ {q : ℝ} {P S U : FiniteLaw} (r : D.Row q P S U),
    Subinvariant D.d q ε P S U → Large H m S → Large H m U →
    ∀ (F G : Jet) (own : Bool), F.Controls (u P) (w P) → G.Controls (u P) (w P) →
      ((MessageLaw.response D.d q D.dp (D.lp.trans_le r.low) S U F G).sub
        (Jet.plain.scale (η * (if own then F.slope 0 else G.slope 0)))).Controls
        (fun x => ρ*u P x) (fun x => ρ*w P x)

namespace Control

variable {D : Bounds} {H m : ℝ} (C : Control D H m) {P : FiniteLaw}

lemma bound (h : D.Mark P) {F : Jet} (hf : F.Controls (C.u P) (C.w P)) :
    F.Bound C.hi := Jet.controls_plain hf (fun x hx => ((C.envelope h).upper x hx).1)
      (fun x hx => ((C.envelope h).upper x hx).2)

end Control
end SparseLaw.MessageLaw
