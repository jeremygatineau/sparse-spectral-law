module

public import SparseLaw.MessageLaw.Neighborhood
public import SparseLaw.MessageLaw.Restore
public import SparseLaw.MessageLaw.Variation

@[expose] public section


/-! # Uniform moment bounds for interpolated lists and updated messages -/

noncomputable section
namespace SparseLaw.MessageLaw
open Finset FiniteLaw

/-- A moment bound also controls every lower nonnegative integer moment. -/
lemma lower_moment {P : FiniteLaw} {j k : ℕ} {M : ℝ} (hj : j ≤ k)
    (h : P.E (fun x => x^k) ≤ M) : P.E (fun x => x^j) ≤ 1+M := by
  have h' : P.E (fun x => x^j) ≤ P.E (fun x => 1+x^k) := by
    apply P.mono
    intro x hx
    rcases le_total x 1 with h1|h1
    · exact (pow_le_one₀ hx h1).trans (le_add_of_nonneg_right (pow_nonneg hx _))
    · exact (pow_le_pow_right₀ h1 hj).trans (le_add_of_nonneg_left zero_le_one)
  rw [P.add, P.const] at h'
  exact h'.trans (by gcongr)

private lemma slot_average {n : ℕ} (L : ListParams n) (P : FiniteLaw) (X : Marks n)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (f : ℝ → ℝ) :
    (∑ i, (P.mix (X.slots i) s hs).E f)/n = (P.mix (X.law L) s hs).E f := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast L.pos.ne'
  simp only [Marks.slots, Marks.law, E_mix, E_empirical, E_atom, sum_add_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  field_simp

theorem blend_budget (d : ℝ) (k : ℕ) (M : ℝ) (hd : 1 < d) (hk : 4 ≤ k) (hm : 0 < M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {n : ℕ} (L : ListParams n), L.d = d → L.v ≤ 1 →
      ∀ P : FiniteLaw, P.E (fun x => x^k) ≤ M → ∀ X : Marks n,
      (X.law L).E (fun x => x^k) ≤ M → ∀ s : ℝ, ∀ hs : s ∈ Set.Icc (0:ℝ) 1,
      let S := X.mix L P s hs
      S.E id ≤ B ∧ S.E (fun x => x^2) ≤ B ∧ S.E (fun x => x^4) ≤ B := by
  obtain ⟨C,hC,H⟩ := ListParams.restore d hd k (by omega) 1 (1+M) one_pos (by positivity)
  have hd0 : 0 < d := by linarith
  refine ⟨1+((1+1)/d^(k-1)*M+C), le_add_of_nonneg_right (by positivity), ?_⟩
  intro n L he hv P hp X hx s hs
  have hq : (P.mix (X.law L) s hs).E (fun x => x^k) ≤ M := by
    rw [E_mix]
    linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hs.2),
      mul_le_mul_of_nonneg_left hx hs.1]
  have h : (X.mix L P s hs).E (fun x => x^k) ≤ (1+1)/d^(k-1)*M+C := by
    unfold Marks.mix ListParams.blend
    apply (H L he hv _ ?_).trans
    · rw [slot_average L]
      exact add_le_add (mul_le_mul_of_nonneg_left hq (by positivity)) le_rfl
    · rw [slot_average L]
      simpa only [pow_one] using! lower_moment (show 1 ≤ k by omega) hq
  exact ⟨by simpa only [pow_one] using! lower_moment (show 1 ≤ k by omega) h,
    lower_moment (by omega) h, lower_moment hk h⟩

theorem base_budget (d : ℝ) (k : ℕ) (M : ℝ) (hd : 1 < d) (hk : 4 ≤ k) (hm : 0 < M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {n : ℕ} (L : ListParams n), L.d = d → L.v ≤ 1 →
      ∀ P : FiniteLaw, P.E (fun x => x^k) ≤ M →
      (base L P).E id ≤ B ∧ (base L P).E (fun x => x^2) ≤ B ∧
        (base L P).E (fun x => x^4) ≤ B := by
  obtain ⟨B,hB,H⟩ := blend_budget d k M hd hk hm
  refine ⟨B,hB,?_⟩
  intro n L he hv P hp
  let X : Marks n := ⟨fun _ => 0, fun _ => le_rfl⟩
  have hx : (X.law L).E (fun x => x^k) ≤ M := by
    simpa [Marks.law, E_empirical, X, zero_pow (show k ≠ 0 by omega)] using hm.le
  simpa only [Marks.mix, ListParams.blend_zero, base] using
    H L he hv P hp X hx 0 ⟨le_rfl,zero_le_one⟩

private lemma update_moment {q l : ℝ} (hl : 0 < l) (hq : 0 < q) (hlq : l ≤ q)
    (S U : FiniteLaw) (k : ℕ) :
    (update q hq S U).E (fun x => x^k) ≤ (l^k)⁻¹ * S.E (fun x => x^k) := by
  rw [← S.mul]
  apply S.mono
  intro s hs
  rw [← U.const ((l^k)⁻¹ * s^k)]
  apply U.mono
  intro u hu
  rw [← div_eq_inv_mul, ← div_pow]
  exact pow_le_pow_left₀ (out_nonneg hq hs hu)
    ((out_le hq hs hu).trans (div_le_div_of_nonneg_left hs hl hlq)) _

/-- Above the threshold, a single exponent gives a strict contraction of the
leading moment term, uniformly in the other input and in the list size. -/
theorem output_budget {d l : ℝ} (hd : 1 < d) (hl : 1/d < l) :
    ∃ k : ℕ, 6 ≤ k ∧ ∀ M : ℝ, 0 < M → ∃ θ B : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < B ∧
      ∀ {n : ℕ} (L : ListParams n), L.d = d → L.v ≤ 1 →
      ∀ (q : ℝ) (hq : 0 < q), l ≤ q → ∀ (X : Marks n) (U : FiniteLaw),
      (X.law L).E id ≤ M → (update q hq (X.input L) U).E (fun x => x^k) ≤
        θ * (X.law L).E (fun x => x^k) + B := by
  have hd0 : 0 < d := by linarith
  have hl0 : 0 < l := lt_trans (by positivity) hl
  have hdl : 1 < d*l := (div_lt_iff₀' hd0).mp hl
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (2*d) hdl
  let k := j + 6
  have hk : 6 ≤ k := by unfold k; omega
  have hpow : 2*d < (d*l)^k :=
    hj.trans_le (pow_le_pow_right₀ hdl.le (Nat.le_add_right _ _))
  have hθ : (l^k)⁻¹ * ((1+1)/d^(k-1)) < 1 := by
    rw [← div_eq_inv_mul, div_lt_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    rw [mul_pow, show d^k = d^(k-1)*d by rw [← pow_succ, Nat.sub_add_cancel (by omega)]] at hpow
    apply lt_of_mul_lt_mul_right _ hd0.le
    linarith only [hpow]
  refine ⟨k,hk,?_⟩
  intro M hm
  obtain ⟨C,hC,H⟩ := ListParams.restore d hd k (by omega) 1 M one_pos hm.le
  refine ⟨(l^k)⁻¹ * ((1+1)/d^(k-1)), (l^k)⁻¹*C, by positivity, hθ, by positivity, ?_⟩
  intro n L he hv q hq hlq X U hx
  have avg (f : ℝ → ℝ) : (∑ i, (X.slots i).E f)/n = (X.law L).E f := by
    simp only [Marks.slots, Marks.law, E_atom, E_empirical]
  have h := H L he hv X.slots ((avg id).trans_le hx)
  rw [avg] at h
  refine (update_moment hl0 hq hlq (X.input L) U k).trans ?_
  rw [mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end SparseLaw.MessageLaw
