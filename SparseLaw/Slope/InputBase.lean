module

public import SparseLaw.MessageLaw.Budget
public import SparseLaw.MessageLaw.Distance

@[expose] public section


/-! # Smooth discrepancy of iid input lists -/

noncomputable section
namespace SparseLaw.Slope
open MessageLaw

variable {n : ℕ} {M B : ℝ} {P Q : FiniteLaw}

lemma input_mix_four (hp : P.E (fun x => x^4) ≤ M) (hq : Q.E (fun x => x^4) ≤ M)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (P.mix Q s hs).E (fun x => x^4) ≤ M := by
  rw [FiniteLaw.E_mix]
  linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left hq hs.1]

lemma input_insert (L : ListParams n) (hd : 1 < L.d) {S : FiniteLaw}
    (hb : S.E id ≤ B) (P Q : FiniteLaw) {J : Jet} (hj : J.Bound 1) :
    |S.E (fun a => P.E (fun x => J.val (a+x/L.d)) - Q.E (fun x => J.val (a+x/L.d)))| ≤
      (1+B)*disc P Q := by
  have hD := disc_nonneg P Q
  refine (S.abs_le (g := fun a => disc P Q + disc P Q * id a) ?_).trans ?_
  · intro a ha
    let K := J.comp (Jet.insert a L.d) (fun x hx => add_nonneg ha (div_nonneg hx L.hd.le))
    have hk : K.Bound (1+a) := by
      intro x hx
      have ht := hj (a+x/L.d) (add_nonneg ha (div_nonneg hx L.hd.le))
      have hu : 1 / L.d ≤ 1 := (div_le_one L.hd).mpr hd.le
      have hu0 := one_div_pos.mpr L.hd
      simp only [K, Jet.comp, Jet.insert, mul_zero, add_zero, abs_mul, abs_of_pos hu0,
        abs_pow]
      constructor
      · exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans
          (ht.1.trans (by nlinarith [div_le_self hx hd.le]))
      · exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hu0.le hu)).trans
          (ht.2.trans (by linarith))
    rw [id_eq, show disc P Q + disc P Q * a = (1+a)*disc P Q by ring]
    exact action_le (by positivity) hk
  · rw [S.add, S.const, S.mul]
    nlinarith

lemma input_base_disc (L : ListParams n) (hd : 1 < L.d)
    (H : ∀ R : FiniteLaw, R.E (fun x => x^4) ≤ M → (base L R).E id ≤ B)
    (hp : P.E (fun x => x^4) ≤ M) (hq : Q.E (fun x => x^4) ≤ M) :
    disc (base L P) (base L Q) ≤ L.d*(1+B)*disc P Q := by
  apply disc_le
  intro J hj
  obtain ⟨s,hs,e⟩ := L.list_mean_value Q (fun _ => P) J.val
  have hb := H _ (input_mix_four hq hp hs)
  have hn := L.hd.trans_le L.hn
  unfold action base
  rw [e, abs_mul, abs_of_nonneg L.prob.1]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) L.prob.1).trans ?_
  calc
    _ ≤ L.d/n * ∑ _i : Fin n, (1+B)*disc P Q := by
      apply mul_le_mul_of_nonneg_left _ L.prob.1
      apply Finset.sum_le_sum
      intro i _
      exact input_insert L hd ((L.E_without_le _ i (f := id) (fun _ _ _ _ h => h)).trans hb)
        P Q hj
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

end SparseLaw.Slope
