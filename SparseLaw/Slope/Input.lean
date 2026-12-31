module

public import SparseLaw.Slope.InputVary
public import SparseLaw.Slope.Insertion

@[expose] public section


/-! # Uniform bounds for the input laws in the insertion formula -/

noncomputable section
namespace SparseLaw.Slope
open MessageLaw

private lemma to_mix (P Q : FiniteLaw) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    disc P (P.mix Q s hs) ≤ disc P Q := by
  apply disc_le
  intro J hj
  have e : action P (P.mix Q s hs) J = s * action P Q J := by
    rw [action, FiniteLaw.E_mix, action]
    ring
  rw [e, abs_mul, abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans
    (by simpa only [one_mul] using action_le (P := P) (Q := Q) one_pos hj)

private lemma delete_slot {n : ℕ} (L : ListParams n) (hd : 1 < L.d)
    {R : FiniteLaw} {M B : ℝ} (hr : R.E (fun x => x^4) ≤ M)
    (hb : (base L R).E id ≤ B) :
    disc (base L R) (rest L R) ≤ L.d*(1+B)*(2*(1+M))*(1/n) := by
  have hs : (rest L R).E id ≤ B :=
    (L.E_without_le _ _ (f := id) (fun _ _ _ _ h => h)).trans hb
  have hB := (FiniteLaw.nonneg (rest L R) (f := id) (fun _ h => h)).trans hs
  apply disc_le
  intro J hj
  have e : action (base L R) (rest L R) J = L.d/n * (rest L R).E
      (fun a => R.E (fun x => J.val (a+x/L.d)) -
        (0 : FiniteLaw).E (fun x => J.val (a+x/L.d))) := by
    rw [action, base, L.E_split _ ⟨0,L.pos⟩, FiniteLaw.sub]
    simp only [FiniteLaw.E_zero, zero_div, add_zero, rest]
    ring
  rw [e, abs_mul, abs_of_nonneg L.prob.1]
  refine (mul_le_mul_of_nonneg_left ((input_insert L hd hs R 0 hj).trans
    (mul_le_mul_of_nonneg_left (input_zero_disc hr) (by positivity))) L.prob.1).trans_eq ?_
  ring

theorem input_estimates (d M : ℝ) (hd : 1 < d) (hM : 1 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ} (L : ListParams n), L.d = d → L.v ≤ 1 →
      ∀ P Q : FiniteLaw, P.E (fun x => x^4) ≤ M → Q.E (fun x => x^4) ≤ M →
      ∀ s : ℝ, ∀ hs : s ∈ Set.Icc (0:ℝ) 1,
      let S := rest L (P.mix Q s hs)
      let U := mid (base L P) (base L Q)
      (base L P).E (fun x => x^4) ≤ C ∧ S.E (fun x => x^4) ≤ C ∧
      U.E (fun x => x^4) ≤ C ∧ disc (base L P) (base L Q) ≤ C * disc P Q ∧
      disc (base L P) S ≤ C * (disc P Q + 1/n) ∧
      disc (base L P) U ≤ C * disc P Q := by
  obtain ⟨B,hB,H⟩ := base_budget d 4 M hd le_rfl (by linarith)
  let A := d*(1+B)
  let C := max B (max A (A*(2*(1+M))))
  have hBC : B ≤ C := le_max_left _ _
  have hAC : A ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hDC : A*(2*(1+M)) ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hc := hB.trans hBC
  refine ⟨C,hc,?_⟩
  intro n L he hv P Q hp hq s hs S U
  have hL : 1 < L.d := he.symm ▸ hd
  have budget := H L he hv
  have compare (T : FiniteLaw) (ht : T.E (fun x => x^4) ≤ M) :
      disc (base L P) (base L T) ≤ C * disc P T := by
    have h := input_base_disc L hL (fun R hr => (budget R hr).1) hp ht
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_right hAC (disc_nonneg P T))
  let R := P.mix Q s hs
  have hr := input_mix_four hp hq hs
  have bp := (budget P hp).2.2
  have bq := (budget Q hq).2.2
  have br := budget R hr
  have pq := compare Q hq
  refine ⟨bp.trans hBC, ?_, (input_mix_four bp bq _).trans hBC, pq, ?_, ?_⟩
  · exact (L.E_without_le (fun _ => R) ⟨0,L.pos⟩ (f := fun x => x^4)
      (fun _ ha _ _ h => pow_le_pow_left₀ ha h _)).trans (br.2.2.trans hBC)
  · have del := delete_slot L hL hr br.1
    rw [he] at del
    rw [mul_add]
    exact (disc_triangle _ (base L R) _).trans (add_le_add
      ((compare R hr).trans (mul_le_mul_of_nonneg_left (to_mix P Q hs) (by linarith)))
      (del.trans (mul_le_mul_of_nonneg_right hDC (by positivity))))
  · exact (to_mix _ _ _).trans pq

end SparseLaw.Slope
