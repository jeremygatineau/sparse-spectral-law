module

public import SparseLaw.MessageLaw.Variation
public import SparseLaw.MessageLaw.Restore

@[expose] public section


/-! # First variation with an independent fresh mark -/

noncomputable section
namespace SparseLaw.MessageLaw.ListParams
open Finset FiniteLaw

variable {n : ℕ}

private lemma mix_average (L : ListParams n) (P : FiniteLaw) (X : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ X i) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (g : ℝ → ℝ) :
    (∑ i, (P.mix (atom (X i) (hx i)) s hs).E g)/n =
      (P.mix (empirical X L.pos hx) s hs).E g := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast L.pos.ne'
  simp only [E_mix, E_empirical, E_atom, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  field_simp

/-- A common input second moment budget controls every interpolated list. -/
theorem blend_second_moment (d M : ℝ) (hd : 1 < d) (hM : 0 < M) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n : ℕ} (L : ListParams n), L.d = d → L.v ≤ 1 →
      ∀ (P : FiniteLaw) (X : Fin n → ℝ) (hx : ∀ i, 0 ≤ X i),
      P.E (fun x => x^2) ≤ M → (empirical X L.pos hx).E (fun x => x^2) ≤ M →
      ∀ (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1),
      (L.blend P (fun i => atom (X i) (hx i)) s hs).E (fun x => x^2) ≤ B := by
  obtain ⟨B,hB,H⟩ := restore d hd 2 le_rfl 1 (1+M) one_pos (by positivity)
  have hd0 : 0 < d := by linarith
  refine ⟨(1+1)/d^(2-1:ℕ)*M+B, by positivity, ?_⟩
  intro n L he hv P X hx hp hy s hs
  let Q := P.mix (empirical X L.pos hx) s hs
  have hq : Q.E (fun x => x^2) ≤ M := by
    unfold Q
    rw [E_mix]
    nlinarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hs.2),
      mul_le_mul_of_nonneg_left hy hs.1]
  have h1 : Q.E id ≤ 1+M := by
    have h : Q.E id ≤ Q.E (fun x => 1+x^2) :=
      Q.mono fun x _ => by simp only [id_eq]; nlinarith [sq_nonneg (x-1)]
    rw [FiniteLaw.add, FiniteLaw.const] at h
    exact h.trans (by gcongr)
  unfold blend
  apply (H L he hv _ ?_).trans
  · rw [mix_average L]
    exact add_le_add (mul_le_mul_of_nonneg_left hq (by positivity)) le_rfl
  · rw [mix_average L]
    exact h1

private lemma shift_sq {d a x : ℝ} (hd : 1 < d) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    (a+x/d)^2 ≤ 2*a^2+2*x^2 := by
  have h : x/d ≤ x := div_le_self hx hd.le
  have hd0 : 0 < d := by linarith
  exact (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl h) 2).trans
    (by nlinarith [sq_nonneg (a-x)])

private lemma mark_bound {d C : ℝ} (hd : 1 < d) (hC : 0 < C) (f : ℝ → ℝ)
    (hf : ∀ x, 0 ≤ x → |f x - f 0| ≤ C*(1+x^2)) (P : FiniteLaw)
    {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    |f (a+x/d) - P.E (fun y => f (a+y/d))| ≤
      C*(2+4*a^2+2*x^2+2*P.E (fun y => y^2)) := by
  have hd0 : 0 < d := by linarith
  have h (z : ℝ) (hz : 0 ≤ z) :
      |f (a+z/d) - f 0| ≤ C*(1+(2*a^2+2*z^2)) :=
    (hf _ (by positivity)).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (shift_sq hd ha hz)) hC.le)
  have hp := P.abs_le h
  simp only [FiniteLaw.sub, FiniteLaw.const, FiniteLaw.mul, FiniteLaw.add] at hp
  apply (abs_sub_le _ (f 0) _).trans
  rw [abs_sub_comm (f 0)]
  linarith [h x hx]

private lemma slot_error (L : ListParams n) (hd : 1 < L.d) (Z : Fin n → FiniteLaw)
    (i : Fin n) (g : ℝ → ℝ) {C K B : ℝ} (hC : 0 < C)
    (hg : ∀ a, 0 ≤ a → |g a| ≤ C*(K+4*a^2))
    (hB : (L.list Z).E (fun a => a^2) ≤ B) :
    |(L.without Z i).E g - (L.list Z).E g| ≤
      L.d/n * (C*(2*K+12*B+8*(Z i).E (fun y => y^2))) := by
  let W := L.without Z i
  have hw : W.E (fun a => a^2) ≤ B :=
    (L.E_without_le Z i (fun _ ha _ _ hab => pow_le_pow_left₀ ha hab 2)).trans hB
  have h (a : ℝ) (ha : 0 ≤ a) :
      |g a - (Z i).E (fun y => g (a+y/L.d))| ≤
        C*(2*K+12*a^2+8*(Z i).E (fun y => y^2)) := by
    have hy (y : ℝ) (hy : 0 ≤ y) :
        |g (a+y/L.d)| ≤ C*(K+4*(2*a^2+2*y^2)) :=
      (hg _ (add_nonneg ha (div_nonneg hy L.hd.le))).trans
        (mul_le_mul_of_nonneg_left (by gcongr; exact shift_sq hd ha hy) hC.le)
    have hz := (Z i).abs_le hy
    simp only [FiniteLaw.mul, FiniteLaw.add, FiniteLaw.const] at hz
    exact (abs_sub _ _).trans (by linarith [hg a ha])
  have hw' := W.abs_le h
  simp only [FiniteLaw.sub, FiniteLaw.mul, FiniteLaw.add, FiniteLaw.const] at hw'
  rw [L.E_split Z i, show ∀ u v : ℝ, u - ((1-L.d/n)*u + L.d/n*v) =
    L.d/n*(u-v) from fun u v => by ring, abs_mul, abs_of_nonneg L.prob.1]
  apply mul_le_mul_of_nonneg_left _ L.prob.1
  exact hw'.trans (by gcongr)

/-- The first variation can use a full independent list at the intermediate
parameter. Restoring the deleted slot costs one more factor of d/n. -/
theorem blend_fresh (d M C : ℝ) (hd : 1 < d) (hM : 0 < M) (hC : 0 < C) :
    ∃ R : ℝ, 0 < R ∧ ∀ {n : ℕ} (L : ListParams n), L.d = d → L.v ≤ 1 →
      ∀ (P : FiniteLaw) (X : Fin n → ℝ) (hx : ∀ i, 0 ≤ X i),
      P.E (fun x => x^2) ≤ M → (empirical X L.pos hx).E (fun x => x^2) ≤ M →
      ∀ (f : ℝ → ℝ), (∀ x, 0 ≤ x → |f x - f 0| ≤ C*(1+x^2)) →
      ∀ {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1),
      ∃ s : ℝ, ∃ hs : s ∈ Set.Icc (0:ℝ) 1,
        let A := fun i => atom (X i) (hx i)
        let Y := empirical X L.pos hx
        let S := L.blend P A s hs
        let Δ := fun x => S.E (fun z => f (z+x/L.d))
        |(L.blend P A b hb).E f - (L.list (fun _ => P)).E f -
          b*L.d*(Y.E Δ - P.E Δ)| ≤ R/n := by
  obtain ⟨B,hB,H⟩ := blend_second_moment d M hd hM
  have hd0 : 0 < d := by linarith
  refine ⟨d*d*(C*(4+12*B+24*M)), by positivity, ?_⟩
  intro n L he hv P X hx hp hy f hf b hb
  let A := fun i => atom (X i) (hx i)
  obtain ⟨s,hs,e⟩ := L.blend_mean_value P A f hb
  refine ⟨s,hs,?_⟩
  let Z := fun i => P.mix (A i) s hs
  let S := L.list Z
  let Δ := fun x => S.E (fun z => f (z+x/L.d))
  let g := fun i a => f (a+X i/L.d) - P.E (fun x => f (a+x/L.d))
  have hd' : 1 < L.d := he.symm ▸ hd
  have hn : (0:ℝ) < n := by exact_mod_cast L.pos
  have err (i : Fin n) :
      |(L.without Z i).E (g i) - S.E (g i)| ≤
        L.d/n * (C*((4+12*B+12*M)+12*(X i)^2)) := by
    have hg (a : ℝ) (ha : 0 ≤ a) :
        |g i a| ≤ C*((2+2*(X i)^2+2*M)+4*a^2) := by
      apply (mark_bound hd' hC f hf P (hx i) ha).trans
      exact mul_le_mul_of_nonneg_left (by linarith) hC.le
    have hz : (Z i).E (fun y => y^2) ≤ M+(X i)^2 := by
      simp only [Z,A,E_mix,E_atom]
      nlinarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hs.2),
        mul_nonneg hs.1 hM.le, mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg (X i))]
    apply (slot_error L hd' Z i (g i) hC hg (H L he hv P X hx hp hy s hs)).trans
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hC.le) L.prob.1
  have sumS : (∑ i, S.E (g i)) = (∑ i, Δ (X i)) - n * P.E Δ := by
    have h (i : Fin n) : S.E (g i) = Δ (X i) - P.E Δ := by
      unfold g
      rw [FiniteLaw.sub, S.swap P (fun a x => f (a+x/L.d))]
    simp only [h, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  let D := fun i => (L.without Z i).E (g i) - S.E (g i)
  have main : (L.blend P A b hb).E f - (L.list (fun _ => P)).E f -
      b*L.d*((empirical X L.pos hx).E Δ - P.E Δ) = b*(L.d/n)*∑ i, D i := by
    rw [e, E_empirical]
    change b*(L.d/n)*(∑ i, (L.without Z i).E (g i)) - _ = _
    unfold D
    rw [sum_sub_distrib, sumS]
    field_simp
  change |(L.blend P A b hb).E f - (L.list (fun _ => P)).E f -
      b*L.d*((empirical X L.pos hx).E Δ - P.E Δ)| ≤ _
  rw [main, abs_mul, abs_of_nonneg (mul_nonneg hb.1 L.prob.1)]
  have hsum := (abs_sum_le_sum_abs D univ).trans (sum_le_sum fun i _ => err i)
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  rw [E_empirical, div_le_iff₀ hn] at hy
  apply (mul_le_mul (show b*(L.d/n) ≤ L.d/n from mul_le_of_le_one_left L.prob.1 hb.2)
    hsum (abs_nonneg _) L.prob.1).trans
  rw [he]
  calc
    _ ≤ d/n * (d/n * (C*(n*(4+12*B+12*M)+12*(M*n)))) := by gcongr; exact le_of_eq (by ring)
    _ = _ := by field_simp; ring

end SparseLaw.MessageLaw.ListParams
