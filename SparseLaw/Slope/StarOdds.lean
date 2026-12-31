module

public import SparseLaw.Slope.StarShift

@[expose] public section


/-! # Uniform interior row estimates and the change in the log odds

The diagonal divided by the third coordinate is d²q/(X Z).
A common shift multiplies X by (dq)⁻ᴺ at each price, changing the
difference of log odds by exactly N times the log price ratio.
-/
open MeasureTheory Filter Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.StarBound
open Stationary Flow Stars Shared

variable {d : ℝ≥0} {q : Fin 2 → Price} {z : Triple Mark} {D l a b : ℝ}

def live (z : Triple Mark) :=
  (∀ i, 0 < z.1.1 i) ∧ (∀ i, 0 < z.1.2 i) ∧ (∀ i, 0 < z.2 i)

def box (a b : ℝ) (z : Triple Mark) :=
  z.1.1 0 ∈ Icc a b ∧ z.1.2 0 ∈ Icc a b ∧ z.2 0 ∈ Icc a b

def floorBound (D l a b : ℝ) := min l (a*a)/(D^2+(b+b)*b)
lemma floor_pos (L : 0 < l) (h : 0 < a) (k : a ≤ b) (u : 1 < D) : 0 < floorBound D l a b := by
  have := h.trans_le k
  unfold floorBound
  positivity

def row0 (d : ℝ≥0) (q : Fin 2 → Price) (i : Fin 2) (z : Triple Mark) :=
  rowAt d q i (0,z)

def den (d : ℝ≥0) (q : Fin 2 → Price) (i : Fin 2) (z : Triple Mark) :=
  (d:ℝ)^2 * q i + (z.1.1 i + z.1.2 i)*z.2 i

lemma row_eq (hd : 0 < (d:ℝ)) (q : Fin 2 → Price) (i : Fin 2) (h : live z) :
    let r := row0 d q i z
    let u := den d q i z
    0 < u ∧ r.1 = (d:ℝ)^2*q i/u ∧ r.2 = z.1.1 i*z.2 i/u ∧ Flow.rest r = z.1.2 i*z.2 i/u := by
  have p := (q i).2.1
  have a := h.1 i
  have b := h.2.1 i
  have c := h.2.2 i
  have j : 0 < den d q i z := by unfold den; positivity
  intro r u
  have E : r.1 = (d:ℝ)^2*q i/u ∧ r.2 = z.1.1 i*z.2 i/u := by
    simp only [r,row0,rowAt,max_self,max_eq_right a.le,max_eq_right b.le,max_eq_right c.le,
      shortRow,row,incoming,zero_add,u,den]
    constructor <;> field_simp
  refine ⟨j,E.1,E.2,?_⟩
  rw [Flow.rest,E.1,E.2]
  have w : 0 < u := j
  field_simp
  unfold u den
  ring

lemma row_inside (hd : 0 < (d:ℝ)) (q : Fin 2 → Price) (i : Fin 2) (h : live z) :
    Inside (row0 d q i z) := by
  obtain ⟨j,A,B,C⟩ := row_eq hd q i h
  have a := h.1 i
  have b := h.2.1 i
  have c := h.2.2 i
  have p := (q i).2.1
  rw [Inside,A,B,C]
  exact ⟨by positivity,by positivity,by positivity⟩

lemma row_bound (hd : 1 < (d:ℝ)) (u : (d:ℝ) ≤ D) (L : l ≤ q 0) (k : 0 < a)
    (h : live z) (e : box a b z) :
    let m := floorBound D l a b
    let r := row0 d q 0 z
    m ≤ r.1 ∧ m ≤ r.2 ∧ m ≤ Flow.rest r := by
  obtain ⟨j,A,B,C⟩ := row_eq (zero_lt_one.trans hd) q 0 h
  have t := h.1 0
  have x := h.2.1 0
  have y := h.2.2 0
  have p := (q 0).2.1
  have b0 := t.trans_le e.1.2
  have v : den d q 0 z ≤ D^2+(b+b)*b := by
    unfold den
    exact add_le_add ((mul_le_of_le_one_right (sq_nonneg _) (q 0).2.2.le).trans
      (pow_le_pow_left₀ (zero_lt_one.trans hd).le u 2))
      (mul_le_mul (add_le_add e.1.2 e.2.1.2) e.2.2.2 y.le (by positivity))
  dsimp only
  rw [A,B,C]
  have U : l ≤ (d:ℝ)^2*q 0 :=
    L.trans (le_mul_of_one_le_left p.le (one_le_pow₀ hd.le))
  refine ⟨div_le_div₀ (by positivity) ((min_le_left ..).trans U) j v,?_,?_⟩
  · exact div_le_div₀ (by positivity)
      ((min_le_right ..).trans (mul_le_mul e.1.1 e.2.2.1 k.le t.le)) j v
  exact div_le_div₀ (by positivity)
    ((min_le_right ..).trans (mul_le_mul e.2.1.1 e.2.2.1 k.le x.le)) j v

def odds (d : ℝ≥0) (q : Fin 2 → Price) (i : Fin 2) (z : Triple Mark) :=
  log ((row0 d q i z).1/Flow.rest (row0 d q i z))

lemma log_odds (hd : 0 < (d:ℝ)) (q : Fin 2 → Price) (i : Fin 2) (h : live z) :
    odds d q i z = log ((d:ℝ)^2*q i) - (log (z.1.2 i)+log (z.2 i)) := by
  obtain ⟨j,A,_,C⟩ := row_eq hd q i h
  have x := h.2.1 i
  have y := h.2.2 i
  have p := (q i).2.1
  rw [odds,A,C,div_div_div_cancel_right₀ j.ne',log_div (by positivity) (by positivity),
    log_mul x.ne' y.ne']

lemma live.shifted (hd : 0 < (d:ℝ)) (q : Fin 2 → Price) (h : live z) : live (shift d q z) := by
  refine ⟨h.1,h.2.1,fun i => ?_⟩
  have p := (q i).2.1
  have v := h.2.2 i
  simp only [shift,stretch,prices]
  positivity

lemma odds_shift (hd : 0 < (d:ℝ)) (q : Fin 2 → Price) (i : Fin 2) (h : live z) :
    odds d q i (shift d q z) = odds d q i z + jumps d * (log d + log (q i)) := by
  have p := (q i).2.1
  have y := h.2.2 i
  rw [log_odds hd q i (h.shifted hd q),log_odds hd q i h]
  simp only [shift,stretch,prices]
  rw [log_mul (by positivity) y.ne',log_pow,log_inv,log_mul hd.ne' p.ne']
  ring

end SparseLaw.Slope.Survival.StarBound
