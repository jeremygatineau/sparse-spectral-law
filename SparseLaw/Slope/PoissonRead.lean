module

public import SparseLaw.Slope.PoissonKept

@[expose] public section


/-! # Rank-independent mixed readings after Poisson deletion

There is one conditional pair measure at order zero, the nonempty
residual pair at order one and unrestricted pairs thereafter.
Each signed position contributes its own Poisson intensity. -/
open MeasureTheory Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open Weak Slightly Inward
variable (L : Lists)

def residual : ℕ → Measure Sums
  | 0 => L.kept
  | 1 => L.both
  | _+2 => L.pair

instance (b : ℕ) : IsFiniteMeasure (L.residual b) := by
  match b with
  | 0 => exact inferInstanceAs (IsFiniteMeasure L.kept)
  | 1 => exact inferInstanceAs (IsFiniteMeasure L.both)
  | _+2 => exact inferInstanceAs (IsFiniteMeasure L.pair)

lemma residual_nn (b : ℕ) : ∀ᵐ z ∂L.residual b, 0 ≤ z.1 ∧ 0 ≤ z.2 := by
  match b with
  | 0 => exact L.kept_valid.mono fun _ h => ⟨h.1.le,h.2⟩
  | 1 => exact ae_restrict_of_ae L.pair_nn
  | _+2 => exact L.pair_nn

def factor (b : ℕ) := ((L.d:ℝ)*L.s)^b/(L.s*(1-L.r))
def charge (b : ℕ) := L.factor b*(L.residual b).real univ

lemma factor_pos (b : ℕ) : 0 < L.factor b :=
  div_pos (pow_pos (mul_pos L.dp L.hs) b) (mul_pos L.hs (sub_pos.mpr L.lt))

lemma charge_zero : L.charge 0 = 1 := by
  have p := mul_pos L.hs (sub_pos.mpr L.lt)
  rw [charge,residual,factor,Measure.real,L.kept_mass,ENNReal.toReal_ofReal p.le,
    pow_zero,div_mul_cancel₀ _ p.ne']

lemma charge_one : L.charge 1 = L.total := by
  rw [charge,residual,factor,L.mass,pow_one,total,scale]
  have := L.hs
  have := sub_pos.mpr L.lt
  field_simp

lemma charge_more (b : ℕ) :
    L.charge (b+2) = ((L.d:ℝ)*L.s)^b * L.d * (L.scale*L.s) := by
  rw [charge,residual,probReal_univ,mul_one,factor,scale,pow_add]
  have := L.hs
  have := sub_pos.mpr L.lt
  field_simp

def J (f : Test) (k : ℕ) (x : ℝ) (P : LogProb) (ps : List LogPair) : ℝ :=
  L.factor ps.length * sumSides ps (fun a =>
    ∫ z, ∫ s, applySlots L.d (logRead f k L.d L.r s x) a z ∂expo
      ∂(L.atLaw P).residual ps.length)

def radialJ (k : ℕ) (x : ℝ) (P : LogProb) (ps : List LogPair) : ℝ :=
  ((L.d:ℝ)*L.s)^ps.length / ((L.d:ℝ)-1)^2 * sumSides ps (fun a =>
    ∫ z, applySlots L.d (radialRead k L.d x) a z
      ∂(if ps.length = 0 then (L.atLaw P).pair else (L.atLaw P).residual ps.length))

end SparseLaw.Slope.LogInsert.Lists
