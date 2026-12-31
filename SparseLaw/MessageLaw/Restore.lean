module

public import SparseLaw.MessageLaw.Lists

@[expose] public section


/-! # Insertion and high moments of a Bernoulli list -/

noncomputable section
namespace SparseLaw.MessageLaw
open Finset FiniteLaw

private def weighted (P Q : FiniteLaw) (f : ℝ → ℝ) :=
  P.E fun x => x * Q.E (fun y => f (y + x))

private lemma weighted_add (P R Q : FiniteLaw) (f : ℝ → ℝ) :
    weighted (P + R) Q f = weighted P (Q + R) f + weighted R (Q + P) f := by
  rw [add_comm Q R, add_comm Q P]
  unfold weighted
  simp only [E_add, add_mul, FiniteLaw.add, FiniteLaw.mul]
  rw [P.swap R (fun x y => y * Q.E (fun z => f (z + (x + y))))]
  simp only [FiniteLaw.mul, add_comm, add_left_comm]

private lemma weighted_sum {ι : Type} [DecidableEq ι] (P : ι → FiniteLaw)
    (s : Finset ι) (Q : FiniteLaw) (f : ℝ → ℝ) :
    weighted (∑ i ∈ s, P i) Q f =
      ∑ i ∈ s, weighted (P i) (Q + ∑ j ∈ s.erase i, P j) f := by
  induction s using Finset.induction_on generalizing Q with
  | empty => simp [weighted]
  | @insert i s hi ih =>
    rw [sum_insert hi, weighted_add, ih, sum_insert hi, erase_insert hi]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hj hi).symm,
      sum_insert (notMem_mono (erase_subset _ _) hi), add_assoc]

namespace ListParams
variable {n : ℕ} (L : ListParams n)

/-- Deleting a slot decreases every test increasing on the nonnegative half-line. -/
lemma E_without_le (X : Fin n → FiniteLaw) (i : Fin n) {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) : (L.without X i).E f ≤ (L.list X).E f := by
  rw [L.split X i, E_add]
  apply FiniteLaw.mono
  intro x hx
  rw [← (L.slot (X i)).const (f x)]
  exact FiniteLaw.mono _ fun y hy => hf hx (add_nonneg hx hy) (le_add_of_nonneg_right hy)

/-- Weighting a test by the list value singles out either the shift or one retained
mark. The mark and the list with that slot deleted are independent. -/
lemma E_insert (X : Fin n → FiniteLaw) (f : ℝ → ℝ) :
    (L.list X).E (fun v => v * f v) = L.v * (L.list X).E f +
      (∑ i, (X i).E (fun x => x * (L.without X i).E (fun s => f (s + x/L.d)))) / n := by
  have e (P : FiniteLaw) : P.E (fun v => v * f v) = weighted P 0 f := by
    simp [weighted]
  rw [e, list, weighted_add, zero_add, zero_add, weighted_sum, Finset.sum_div]
  congr 1
  · simp only [weighted, E_atom, E_add, add_comm]
  apply sum_congr rfl
  intro i _
  unfold weighted without
  rw [E_slot, zero_mul, mul_zero, zero_add]
  simp_rw [div_eq_inv_mul (b := L.d), mul_assoc, FiniteLaw.mul]
  have hd := L.hd
  field_simp

private lemma split_power (j : ℕ) (t : ℝ) (ht : 1 < t) :
    ∃ A : ℝ, 0 < A ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (b + a)^j ≤ t * a^j + A * b^j := by
  have h : ∀ᶠ r : ℝ in nhds 1, r^j < t :=
    (continuousAt_id.pow j) (Iio_mem_nhds (by simpa using ht))
  obtain ⟨r,hr,ht'⟩ := h.exists_gt
  have hr' : 0 < r - 1 := by linarith
  refine ⟨(1 + 1/(r-1))^j, by positivity, ?_⟩
  intro a b ha hb
  rcases le_total b ((r-1)*a) with hba|hba
  · apply le_add_of_le_of_nonneg _ (by positivity)
    calc
      _ ≤ (r*a)^j := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by rw [mul_pow]; gcongr
  · have ha' : a ≤ b / (r-1) := (le_div_iff₀ hr').mpr (by linarith)
    have ht0 : 0 < t := by linarith
    apply le_add_of_nonneg_of_le (by positivity)
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
    exact add_le_add le_rfl ha'

private lemma insertion_bound (P Q : FiniteLaw) {d t A M : ℝ} (hd : 0 < d)
    (hA : 0 < A) (j : ℕ)
    (splitPow : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (b+a)^j ≤ t*a^j + A*b^j)
    (hQ : Q.E (fun s => s^j) ≤ M) :
    P.E (fun x => x * Q.E (fun s => (s + x/d)^j)) ≤
      t/d^j * P.E (fun x => x^(j+1)) + (A*M) * P.E id := by
  rw [← P.mul, ← P.mul, ← P.add]
  apply P.mono
  intro x hx
  have h := Q.mono (fun s hs => splitPow (x/d) s (div_nonneg hx hd.le) hs)
  rw [Q.add, Q.const, Q.mul] at h
  calc
    _ ≤ x * (t*(x/d)^j + A*M) := by
      exact mul_le_mul_of_nonneg_left (h.trans (by gcongr)) hx
    _ = _ := by rw [div_pow, pow_succ, id_eq]; ring

private lemma moment_step (X : Fin n → FiniteLaw) (hv : L.v ≤ 1)
    {t A C : ℝ} (hA : 0 < A) (j : ℕ)
    (splitPow : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (b+a)^j ≤ t*a^j + A*b^j)
    (hm : (∑ i, (X i).E id) / n ≤ C) :
    (L.list X).E (fun v => v^(j+1)) ≤
      t/L.d^j * ((∑ i, (X i).E (fun x => x^(j+1))) / n) +
      (1+A*C) * (L.list X).E (fun v => v^j) := by
  let M := (L.list X).E (fun v => v^j)
  have hM : 0 ≤ M := FiniteLaw.nonneg _ fun _ hx => pow_nonneg hx _
  have h (i : Fin n) := insertion_bound (X i) (L.without X i) L.hd hA j splitPow
    (show (L.without X i).E (fun s => s^j) ≤ M from L.E_without_le X i
      fun _ hx _ _ hxy => pow_le_pow_left₀ hx hxy _)
  have hs := div_le_div_of_nonneg_right (sum_le_sum (s := univ) fun i _ => h i)
    (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, add_div, mul_div_assoc, mul_div_assoc] at hs
  conv_lhs => rw [show (fun v : ℝ => v^(j+1)) = (fun v => v * v^j) by
    funext; exact pow_succ' _ _]
  rw [L.E_insert X (fun v => v^j)]
  refine (add_le_add (mul_le_mul_of_nonneg_right hv hM) hs).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hm (mul_nonneg hA.le hM)))).trans_eq ?_
  unfold M
  ring

private lemma absorb (j : ℕ) (D η : ℝ) (hD : 0 < D) (hη : 0 < η) (P : FiniteLaw) :
    D * P.E (fun x => x^j) ≤ η * P.E (fun x => x^(j+1)) + D * (D/η)^j := by
  rw [← P.mul, ← P.mul, ← P.const (D * (D/η)^j), ← P.add]
  apply P.mono
  intro x hx
  rcases le_total x (D/η) with h|h
  · apply le_add_of_nonneg_of_le (by positivity)
    gcongr
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hη).mp h) (pow_nonneg hx _)

/-- A bounded mean restores the high-moment bound uniformly in the list size. -/
theorem restore (d : ℝ) (hd : 1 < d) (k : ℕ) (hk : 2 ≤ k)
    (ε C : ℝ) (hε : 0 < ε) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n : ℕ} (L : ListParams n), L.d = d → L.v ≤ 1 →
      ∀ X : Fin n → FiniteLaw, (∑ i, (X i).E id)/n ≤ C →
        (L.list X).E (fun v => v^k) ≤
          (1+ε)/d^(k-1) * ((∑ i, (X i).E (fun x => x^k))/n) + B := by
  obtain _ | j := k
  · omega
  have hd0 : 0 < d := by linarith
  have hη : 0 < ε/2 := by positivity
  obtain ⟨A,hA,hs⟩ := split_power j (1+ε/2) (by linarith)
  let D := (1+ε)*(1+A*C)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D * (D/(ε/2))^j / (1+ε/2), by positivity, ?_⟩
  intro n L he hv X hm
  have h := L.moment_step X hv hA j hs hm
  rw [he] at h
  have hy := absorb j D (ε/2) hD hη (L.list X)
  unfold D at hy ⊢
  rw [Nat.add_sub_cancel]
  apply le_of_mul_le_mul_left _ (show 0 < 1+ε/2 by positivity)
  rw [mul_add, mul_div_cancel₀ _ (by positivity : (1:ℝ)+ε/2 ≠ 0)]
  have hscale := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+ε by positivity)
  have scale : (1+ε/2)/d^j = (1+ε/2) * (d^j)⁻¹ := by field_simp
  rw [scale] at hscale
  rw [div_eq_mul_inv (1+ε) (d^j)]
  linarith only [hscale, hy]

end ListParams
end SparseLaw.MessageLaw
