module

public import SparseLaw.Slope.Values
public import SparseLaw.Slope.Secant
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


/-! # Comparing secants without comparing derivatives of different jets

Use a common forward step equal to the square root of the value error.
The variable step is introduced only in the explicit scalar price. -/
noncomputable section
namespace SparseLaw.Slope
open MessageLaw
open scoped NNReal

def Taylor (l q C : ℝ) (f : ℝ → ℝ) :=
  ∃ a : ℝ, ∀ t : ℝ, l ≤ t → |f t - f q - (t-q)*a| ≤ C*(t-q)^2

variable {l q C V δ t r E : ℝ} {f g : ℝ → ℝ}

private lemma sec_near {a : ℝ} (ht : t ≠ q)
    (e : |f t - f q - (t-q)*a| ≤ C*(t-q)^2) :
    |sec q t f - a| ≤ C*|t-q| := by
  have h := sub_ne_zero.mpr ht
  rw [sec, div_sub' h, abs_div, div_le_iff₀ (abs_pos.mpr h),
    mul_assoc, ← sq, sq_abs]
  exact e

lemma Taylor.common (hc : 0 ≤ C) (hf : Taylor l q C f) (hg : Taylor l q C g)
    (hq : l ≤ q) (ht : l ≤ t) (hr : l ≤ r) (nt : t ≠ q) (nr : r ≠ q)
    (et : |t-q| ≤ δ) (er : |r-q| ≤ δ) (he : 0 < E) (he' : δ ≤ Real.sqrt E)
    (e : ∀ p : ℝ, l ≤ p → |f p - g p| ≤ V * E) :
    |sec q t f - sec q r g| ≤ (4*C+2*V)*Real.sqrt E := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  let s := Real.sqrt E
  have sp : 0 < s := Real.sqrt_pos.2 he
  have sqs : s^2 = E := Real.sq_sqrt he.le
  have near : l ≤ q+s := by linarith
  have small : |a-b| ≤ (2*C+2*V)*s := by
    have H := abs_le.mp (ha _ near)
    have I := abs_le.mp (hb _ near)
    rw [add_sub_cancel_left, sqs] at H I
    have A := abs_le.mp (e q hq)
    have B := abs_le.mp (e _ near)
    apply le_of_mul_le_mul_right _ sp
    rw [mul_assoc, ← sq, sqs, ← abs_of_pos sp, ← abs_mul]
    rw [abs_le]
    constructor <;> linarith only [A,B,H,I]
  have ht' := (sec_near (f := f) nt (ha t ht)).trans
    (mul_le_mul_of_nonneg_left (et.trans he') hc)
  have hr' := (sec_near (f := g) nr (hb r hr)).trans
    (mul_le_mul_of_nonneg_left (er.trans he') hc)
  change |a-b| ≤ (2*C+2*V)*Real.sqrt E at small
  rw [abs_le] at ht' hr' small ⊢
  constructor <;> linarith only [ht',hr',small]

variable {d : ℝ≥0} {u : ℝ}

structure Costs (B : Box d l u) where
  P : ℝ
  V : ℝ
  hp : 1 ≤ P
  hv : 1 ≤ V
  taylor : ∀ {q : ℝ}, l ≤ q → ∀ {J : Jet}, J.Bound B.hi →
    ∀ {S : FiniteLaw}, S.E (fun x => x^4) ≤ B.C →
    Taylor l q P (priceMap J S) ∧ Taylor l q P (fun p => radial p S S)
  compare : ∀ {p : ℝ} (hp : l ≤ p) {δ : ℝ} {R₀ S U S' U' : FiniteLaw},
    Close B.C δ R₀ S → Close B.C δ R₀ U → Close B.C δ R₀ S' → Close B.C δ R₀ U' →
    ∀ {J I : Jet}, J.Bound B.hi → I.Bound B.hi → ∀ {E : ℝ}, 0 ≤ E → Values E J I →
    let h := B.lp.trans_le hp
    let r := V*(E+δ)
    Values r (H d p B.dp h S U J) (H d p B.dp h S' U' I) ∧
    Values r (fluxJet d p B.dp h S U) (fluxJet d p B.dp h S' U') ∧
    |priceMap J S p - priceMap I S' p| ≤ r ∧
    |radial p S S - radial p S' S'| ≤ r

lemma Values.mono {x y : ℝ} {J I : Jet} (h : Values x J I) (e : x ≤ y) : Values y J I :=
  fun t ht => (h t ht).trans (mul_le_mul_of_nonneg_right e (by positivity))

lemma Values.scale {x y : ℝ} {J I : Jet} (h : Values x J I) {k : ℝ}
    (hk : 0 < k) (he : x ≤ k*y) : Values y (J.scale k⁻¹) (I.scale k⁻¹) := by
  intro t ht
  simp only [Jet.scale, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hk)]
  rw [inv_mul_le_iff₀ hk, ← mul_assoc]
  exact (h.mono he) t ht

theorem costs (B : Box d l u) : Nonempty (Costs B) := by
  obtain ⟨P,hP,price⟩ := price_taylor B.lp (show 1 ≤ 1+B.C by linarith [B.hC]) B.hip
  obtain ⟨V,hV,compare⟩ := values_bound B.hd B.lp B.hC B.hip
  refine ⟨P,4*V,hP,by linarith,?_,?_⟩
  · intro q hq J hj S hs
    have t := price J hj S (lower_moment (by decide : 2 ≤ 4) hs) q hq
    obtain ⟨a,_,ha⟩ := t _ (Set.mem_insert _ _)
    obtain ⟨b,_,hb⟩ := t _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact ⟨⟨a,fun p hp => (ha p hp).1⟩,⟨b,fun p hp => (hb p hp).1⟩⟩
  · intro p hp δ R₀ S U S' U' hs hu hs' hu' J I hj hi E he e h r
    have v := zero_lt_one.trans_le hV
    have b {X Y : FiniteLaw} (x : Close B.C δ R₀ X) (y : Close B.C δ R₀ Y) :
        V*(E+disc S S'+disc X Y) ≤ r := by
      dsimp only [r]
      nlinarith only [mul_nonneg v.le he, mul_le_mul_of_nonneg_left (hs.dist hs') v.le,
        mul_le_mul_of_nonneg_left (x.dist y) v.le]
    obtain ⟨α,β,_,_⟩ := compare hp hs.1 hu.1 hs'.1 hu'.1 hj hi he e
    obtain ⟨_,_,γ,φ⟩ := compare hp hs.1 hs.1 hs'.1 hs'.1 hj hi he e
    exact ⟨α.mono (b hu hu'), β.mono (b hu hu'), γ.trans (b hs hs'), φ.trans (b hs hs')⟩

end SparseLaw.Slope
