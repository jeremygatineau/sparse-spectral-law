module

public import SparseLaw.MessageLaw.Prepare
public import SparseLaw.Slope.InsertionRadial

@[expose] public section


/-! # Positive-width laws on a compact price interval

The approximation size is free. At each price and width the entire
neighborhood of the rounded law uses the same pair of derivative bounds.
In particular the intermediate list for a mean value theorem need not
be the same for different tests. -/
noncomputable section
namespace SparseLaw.Slope
open MessageLaw MeasureTheory Stationary.Tree
open scoped NNReal

def law (d : ℝ≥0) (n : ℕ) (q v : ℝ) : FiniteLaw := by
  classical
  exact if h : Nonempty (Rounded d q v n) then (Classical.choice h).P else 0

lemma law_eq {d : ℝ≥0} {q v : ℝ} {n : ℕ} (hd : 0 < (d:ℝ))
    (hq : 0 < q) (hv : 0 < v) (hn : 0 < n) :
    ∃ R : Rounded d q v n, law d n q v = R.P := by
  have h := rounded_exists hd hq hv hn
  exact ⟨Classical.choice h, dite_eq_left h⟩

structure Ball (lo hi : ℝ) where
  u : ℝ → ℝ
  w : ℝ → ℝ
  env : Envelopes u w lo hi

def Ball.Has {lo hi : ℝ} (B : Ball lo hi) (J : Jet) : Prop :=
  J.Controls B.u B.w

lemma Ball.bound {lo hi : ℝ} (B : Ball lo hi) {J : Jet} (h : B.Has J) :
    J.Bound hi :=
  J.controls_plain h (fun x hx => (B.env.upper x hx).1) fun x hx => (B.env.upper x hx).2

/-- The two responses in the exact difference of iid product laws. -/
def H (d q : ℝ) (hd : 0 < d) (hq : 0 < q) (S U : FiniteLaw) (J : Jet) :=
  response d q hd hq S U J (J.scale (-1))

structure Box (d : ℝ≥0) (l u : ℝ) where
  hd : 1 < (d:ℝ)
  hl : 1/(d:ℝ) < l
  lu : l ≤ u
  hu : u < 1
  n₀ : ℕ
  large : (d:ℝ) ≤ n₀
  v₀ : ℝ
  vp : 0 < v₀
  vt : v₀ ≤ 1
  M : ℝ
  hM : 1 ≤ M
  C : ℝ
  hC : 1 ≤ C
  r : ℝ
  hr : 0 < r
  ρ : ℝ
  ρp : 0 < ρ
  ρlt : ρ < 1
  lo : ℝ
  hi : ℝ
  lop : 0 < lo
  hip : 0 < hi
  estimate : ∀ {n : ℕ}, n₀ ≤ n → ∀ {q v : ℝ}, q ∈ Set.Icc l u → v ∈ Set.Ioc 0 v₀ →
    ∀ L : ListParams n, L.d = (d:ℝ) → L.v = v → ∀ hq : 0 < q,
    let P := law d n q v
    let R := base L P
    (∫ w, stationary d q v w ^ 2 ∂poisson d) ≤ M ∧
    P.E (fun x => x^4) ≤ M ∧
    |P.E id - Stationary.mean d q v| ≤ 1/(n:ℝ) ∧
    disc (update q hq R R) P ≤ M/n ∧
    |radial q R R - Stationary.regularized d q v| ≤ M/n ∧
    ∃ B : Ball lo hi, ∀ Q : FiniteLaw, Q.E (fun x => x^4) ≤ M → disc P Q ≤ r →
      ∀ (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (J : Jet), B.Has J →
        B.Has ((H L.d q L.hd hq (rest L (P.mix Q s hs)) (mid R (base L Q)) J).scale ρ⁻¹)
  input : ∀ {n : ℕ} (L : ListParams n), L.d = (d:ℝ) → L.v ≤ 1 →
    ∀ P Q : FiniteLaw, P.E (fun x => x^4) ≤ M → Q.E (fun x => x^4) ≤ M →
    ∀ s : ℝ, ∀ hs : s ∈ Set.Icc (0:ℝ) 1,
    let S := rest L (P.mix Q s hs)
    let U := mid (base L P) (base L Q)
    (base L P).E (fun x => x^4) ≤ C ∧ S.E (fun x => x^4) ≤ C ∧
    U.E (fun x => x^4) ≤ C ∧ disc (base L P) (base L Q) ≤ C * disc P Q ∧
    disc (base L P) S ≤ C * (disc P Q + 1/n) ∧ disc (base L P) U ≤ C * disc P Q

namespace Box
variable {d : ℝ≥0} {l u : ℝ} (B : Box d l u)
include B
lemma dp : 0 < (d:ℝ) := zero_lt_one.trans B.hd
lemma lp : 0 < l := (one_div_pos.mpr B.dp).trans B.hl
lemma np {n : ℕ} (hn : B.n₀ ≤ n) : 0 < n :=
  by exact_mod_cast B.dp.trans_le (B.large.trans (Nat.cast_le.mpr hn))

def slots {n : ℕ} (hn : B.n₀ ≤ n) (v : ℝ) (hv : 0 < v) : ListParams n :=
  ⟨d, v, B.dp, B.large.trans (Nat.cast_le.mpr hn), hv.le⟩

end Box
end SparseLaw.Slope
