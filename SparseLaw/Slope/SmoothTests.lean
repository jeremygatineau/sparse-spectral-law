module

public import SparseLaw.Slope.SmoothMean

@[expose] public section


/-! # The graph model and bounded derivatives -/
open MeasureTheory Set Filter Topology Real
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert
namespace C1

lemma smooth_one (f : C1) : SmoothBound 1 f.val ‖f‖ :=
  SmoothBound.step (fun u => (f.val.norm_coe_le_norm u).trans f.val_le) f.deriv
    (SmoothBound.zero f.slope.continuous fun u => (f.slope.norm_coe_le_norm u).trans f.slope_le)

lemma val_deriv (f : C1) : _root_.deriv f.val = f.slope := funext fun u => (f.deriv u).deriv

end C1

namespace SmoothBound
variable {f : ℝ → ℝ} {n : ℕ} {M : ℝ}

def toC1 (h : SmoothBound (n+1) f M) : C1 :=
  ⟨(C1.bounded f h.smooth.continuous M h.val,
    C1.bounded (deriv f) h.prime.smooth.continuous M h.prime.val),h.diff⟩

lemma test_bound {k : C1} (h : SmoothBound (n+1) k.val M) : ‖k‖ ≤ M := by
  have p := h.prime
  rw [k.val_deriv] at p
  exact max_le (BoundedContinuousFunction.norm_le_of_nonempty.mpr h.val)
    (BoundedContinuousFunction.norm_le_of_nonempty.mpr p.val)

lemma norm (h : SmoothBound (n+1) f M) : ‖h.toC1‖ ≤ M := test_bound (k := h.toC1) h

lemma restrict (h : SmoothBound n f M) {i : ℕ} (l : i ≤ n) : SmoothBound i f M :=
  ⟨h.smooth.of_le (by exact_mod_cast l),fun j e => h.bound j (e.trans l)⟩

end SmoothBound

namespace Branch
variable {Ω : Type} [MeasurableSpace Ω] (P : Branch Ω)

/-- The same bound applies to every positive power of the signed
coefficient. The two log derivatives in Branch are the only relations
required between that coefficient and the next state. -/
structure Powers (n : ℕ) (M : ℝ) : Prop where
  pos : 0 ≤ M
  jets : ∀ j : ℕ, 1 ≤ j → ∀ᵐ z ∂P.law, SmoothBound n (fun u => P.c u z ^ j) M

variable {P} {n : ℕ} {M : ℝ}

lemma Powers.coeff (h : P.Powers n M) :
    ∀ᵐ z ∂P.law, SmoothBound n (fun u => P.c u z) M := by simpa using h.jets 1 le_rfl

lemma Powers.lower (h : P.Powers (n+1) M) : P.Powers n M :=
  ⟨h.pos,fun j p => (h.jets j p).mono fun _ b => b.lower⟩

lemma Powers.restrict (h : P.Powers n M) {k : ℕ} (l : k ≤ n) : P.Powers k M :=
  ⟨h.pos,fun j p => (h.jets j p).mono fun _ b => b.restrict l⟩

end Branch
end SparseLaw.Slope.LogInsert
