module

public import SparseLaw.MessageLaw.Kernel
public import SparseLaw.MessageLaw.Restore

@[expose] public section


/-! # A supersolution inequality for finite Bernoulli lists -/

noncomputable section
namespace SparseLaw.MessageLaw
namespace ListParams
open Finset

variable {n : ℕ} (L : ListParams n) (P : FiniteLaw)

/-- Inserting an independent mark into the full list gives a lower bound
for the weighted expectation, since deleting its slot increases the test. -/
lemma E_insert_antitone {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Ici 0)) :
    let S := L.list (fun _ => P)
    S.E (fun s => P.E (fun x => x * f (s + x/L.d))) ≤
      S.E (fun s => (s - L.v) * f s) := by
  let X : Fin n → FiniteLaw := fun _ => P
  let S := L.list X
  dsimp only
  simp only [sub_mul, FiniteLaw.sub, FiniteLaw.mul, E_insert, add_sub_cancel_left]
  rw [S.swap P (fun s x => x * f (s + x/L.d))]
  let c := P.E (fun x => x * S.E (fun s => f (s + x/L.d)))
  have hn := L.hd.trans_le L.hn
  refine le_trans (b := (∑ _i : Fin n, c) / n) ?_ ?_
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ hn.ne']
    simp only [c, S, X, FiniteLaw.mul, le_refl]
  apply div_le_div_of_nonneg_right _ hn.le
  apply sum_le_sum
  intro i _
  apply P.mono
  intro x hx
  apply mul_le_mul_of_nonneg_left _ hx
  unfold S
  rw [L.split X i, FiniteLaw.E_add]
  apply FiniteLaw.mono
  intro s hs
  apply FiniteLaw.le
  intro y hy
  have hd := L.hd
  exact hf (show 0 ≤ s + x/L.d by positivity)
    (show 0 ≤ s + y + x/L.d by positivity) (by gcongr; exact le_add_of_nonneg_right hy)

private lemma insert_div {q c r : ℝ} (hq : 0 < q) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    let S := L.list (fun _ => P)
    S.E (fun s => P.E (fun x => x * (r / (q + c*(s + x/L.d))^2))) ≤
      S.E (fun s => (s - L.v) * (r / (q + c*s)^2)) := by
  apply L.E_insert_antitone P (f := fun s => r / (q + c*s)^2)
  intro s hs u _ hsu
  change 0 ≤ s at hs
  exact div_le_div_of_nonneg_left hr (by positivity) (by gcongr)

private lemma response {d p c r x : ℝ} (hd : 0 < d) (hp : 0 < p)
    (hc : 0 ≤ c) (hx : 0 ≤ x) :
    d * (r / (d*p^2) * (x / (1 + c/p*x/d)^2)) =
      x * (r / (p + c*(x/d))^2) := by
  field_simp

private lemma first {q s t : ℝ} (hq : 0 < q) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let S := L.list (fun _ => P)
    S.E (fun u => L.d * (a L.d q s u t * W L.d P (A L.d q s u t))) ≤
      S.E (fun u => (u - L.v) * (q / (q + u*(s+t/L.d))^2)) := by
  have hd := L.hd
  refine le_trans ?_ ((L.insert_div P hq (show 0 ≤ s+t/L.d by positivity) hq.le).trans_eq ?_)
  · apply FiniteLaw.mono
    intro u hu
    unfold W a A out
    rw [← P.mul, ← P.mul]
    apply le_of_eq
    apply P.congr
    intro x hx
    rw [response hd (by positivity) (by positivity) hx]
    ring
  · apply FiniteLaw.congr
    intro u _
    rw [mul_comm (s+t/L.d) u]

private lemma second {q u t : ℝ} (hq : 0 < q) (hu : 0 ≤ u) (ht : 0 ≤ t) :
    let S := L.list (fun _ => P)
    S.E (fun s => L.d * (b L.d q s u t * W L.d P (B L.d q s u t))) ≤
      S.E (fun s => (s - L.v) * (u^2 / (q + u*(s+t/L.d))^2)) := by
  have hd := L.hd
  refine le_trans ?_ ((L.insert_div P (show 0 < q + u*(t/L.d) by positivity)
    hu (sq_nonneg u)).trans_eq ?_)
  · apply FiniteLaw.mono
    intro s hs
    unfold W b B out
    rw [← P.mul, ← P.mul]
    apply le_of_eq
    apply P.congr
    intro x hx
    rw [div_pow, ← div_mul_eq_div_div, mul_comm _ L.d, response hd (by positivity) hu hx]
    ring
  · apply FiniteLaw.congr
    intro s _
    ring

private lemma combine {q s u t : ℝ} (hq : 0 < q) (hs : 0 ≤ s) (hu : 0 ≤ u) (ht : 0 ≤ t) :
    (u - L.v) * (q / (q + u*(s+t/L.d))^2) +
      (s - L.v) * (u^2 / (q + u*(s+t/L.d))^2) ≤
      out q u s / (1 + t * out q u s / L.d)^2 := by
  have hd := L.hd
  have hv := L.hv
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine le_trans (b := u*(q+u*s) / (q + u*(s+t/L.d))^2) ?_ ?_
  · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [mul_nonneg hv hq.le, mul_nonneg hv (sq_nonneg u)]
  · apply le_of_eq
    unfold out
    rw [mul_comm s u]
    field_simp
    ring

/-- The derivative kernel is dominated by the weight of the updated law.
No stationarity hypothesis on the input law is needed. -/
theorem super {q t : ℝ} (hq : 0 < q) (ht : 0 ≤ t) :
    let S := L.list (fun _ => P)
    K L.d q S S (W L.d P) (W L.d P) t ≤ W L.d (update q hq S S) t := by
  intro S
  let F := fun s u => L.d * (a L.d q s u t * W L.d P (A L.d q s u t))
  let G := fun s u => L.d * (b L.d q s u t * W L.d P (B L.d q s u t))
  let H := fun s u => (u - L.v) * (q / (q + u*(s+t/L.d))^2)
  let J := fun s u => (s - L.v) * (u^2 / (q + u*(s+t/L.d))^2)
  calc
    _ = S.E (fun s => S.E (F s)) + S.E (fun s => S.E (G s)) := by
      simp only [K, F, G, FiniteLaw.mul, FiniteLaw.add, mul_add]
    _ ≤ S.E (fun s => S.E (H s)) + S.E (fun s => S.E (J s)) := by
      apply add_le_add
      · exact S.mono fun _ hs => L.first P hq hs ht
      · rw [S.swap S G, S.swap S J]
        exact S.mono fun _ hu => L.second P hq hu ht
    _ ≤ S.E (fun s => S.E (fun u => out q u s / (1 + t * out q u s / L.d)^2)) := by
      rw [← S.add]
      apply S.mono
      intro s hs
      rw [← S.add]
      exact S.mono fun _ hu => L.combine hq hs hu ht
    _ = _ := S.swap S (fun s u => out q u s / (1 + t * out q u s / L.d)^2)

end ListParams
end SparseLaw.MessageLaw
