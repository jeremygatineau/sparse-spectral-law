module

public import SparseLaw.Slope.InputBase

@[expose] public section


/-! # Varying the deterministic shift of an iid list -/

noncomputable section
namespace SparseLaw.Slope
open MessageLaw

lemma input_increment {J : Jet} (hj : J.Bound 1) {x y r : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxr : x ≤ r) (hyr : y ≤ r) :
    |J.val x - J.val y| ≤ (1+r)*|x-y| := by
  have b := (convex_Icc (0:ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc 0 r) (f := J.val) (f' := J.slope) (C := 1+r)
    (fun z hz => (J.first z hz.1).hasDerivWithinAt)
    (fun z hz => by rw [Real.norm_eq_abs]; exact (hj z hz.1).1.trans (by linarith [hz.2]))
    (show y ∈ Set.Icc 0 r from ⟨hy,hyr⟩) ⟨hx,hxr⟩
  simpa only [Real.norm_eq_abs] using b

lemma input_zero_disc {M : ℝ} {P : FiniteLaw} (hp : P.E (fun x => x^4) ≤ M) :
    disc P 0 ≤ 2*(1+M) := by
  apply disc_le
  intro J hj
  rw [action, FiniteLaw.E_zero, ← P.const (J.val 0), ← P.sub]
  refine (P.abs_le (g := fun x => x^1 + x^2) ?_).trans ?_
  · intro x hx
    simpa only [sub_zero, abs_of_nonneg hx, add_mul, one_mul, pow_one, sq] using
      input_increment hj hx (le_refl 0) le_rfl hx
  · rw [P.add]
    linarith only [lower_moment (show 1 ≤ 4 by decide) hp, lower_moment (show 2 ≤ 4 by decide) hp]

theorem base_vary (d M : ℝ) (hd : 1 < d) (hM : 1 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ} (L L' : ListParams n), L.d = d → L'.d = d →
      L.v ≤ 1 → L'.v ≤ 1 → ∀ P : FiniteLaw, P.E (fun x => x^4) ≤ M →
      disc (base L P) (base L' P) ≤ C * |L.v - L'.v| := by
  obtain ⟨B,hB,H⟩ := base_budget d 4 M hd le_rfl (by linarith)
  refine ⟨2+B, by linarith, ?_⟩
  intro n L L' he he' hv hv' P hp
  let S := ∑ _i : Fin n, L.slot P
  have same : L'.slot P = L.slot P := by
    ext f
    rw [L'.E_slot, L.E_slot, he, he']
  have hb := (H L he hv P hp).1
  rw [base, ListParams.list, FiniteLaw.E_add, FiniteLaw.E_atom] at hb
  have hs : S.E id ≤ B := (S.mono (g := fun a => id (L.v+a))
    (fun _ _ => le_add_of_nonneg_left L.hv)).trans hb
  apply disc_le
  intro J hj
  simp only [action, base, ListParams.list, same, FiniteLaw.E_add, FiniteLaw.E_atom]
  rw [← S.sub]
  refine (S.abs_le (g := fun a => |L.v-L'.v| * (2 + id a)) ?_).trans ?_
  · intro a ha
    have h := input_increment hj (add_nonneg L.hv ha) (add_nonneg L'.hv ha)
      (add_le_add_left hv a) (add_le_add_left hv' a)
    rw [add_sub_add_right_eq_sub] at h
    rw [mul_comm, id_eq, show (2:ℝ)+a = 1+(1+a) by ring]
    exact h
  · rw [S.mul, S.add, S.const, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

end SparseLaw.Slope
