module

public import SparseLaw.MessageLaw.Radial
public import SparseLaw.MessageLaw.Variation

@[expose] public section


/-! # Exact insertion for two iid lists -/

noncomputable section
namespace SparseLaw.Slope
open MessageLaw

variable {n : ℕ}

def mid (S U : FiniteLaw) : FiniteLaw :=
  S.mix U (1/2) (by norm_num : (1/2:ℝ) ∈ Set.Icc 0 1)

def rest (L : ListParams n) (P : FiniteLaw) : FiniteLaw :=
  L.without (fun _ => P) ⟨0,L.pos⟩

private lemma polarize (P Q : FiniteLaw) (f : ℝ → ℝ → ℝ) :
    Q.E (fun x => Q.E (f x)) - P.E (fun x => P.E (f x)) =
      Q.E (fun x => (mid P Q).E (fun y => f x y + f y x)) -
      P.E (fun x => (mid P Q).E (fun y => f x y + f y x)) := by
  simp only [FiniteLaw.add]
  rw [Q.swap (mid P Q) (fun x y => f y x), P.swap (mid P Q) (fun x y => f y x)]
  simp only [mid, FiniteLaw.E_mix, FiniteLaw.add, FiniteLaw.mul]
  ring

/-- A single interpolation point suffices for both arguments of the test. -/
lemma pair_change (L : ListParams n) (P Q : FiniteLaw) (f : ℝ → ℝ → ℝ) :
    ∃ s : ℝ, ∃ hs : s ∈ Set.Icc (0:ℝ) 1,
      let U := mid (base L P) (base L Q)
      let g := fun t => L.d * (rest L (P.mix Q s hs)).E (fun a =>
        U.E (fun u => f (a+t/L.d) u + f u (a+t/L.d)))
      (base L Q).E (fun x => (base L Q).E (f x)) -
        (base L P).E (fun x => (base L P).E (f x)) = Q.E g - P.E g := by
  let U := mid (base L P) (base L Q)
  let F := fun x => U.E (fun y => f x y + f y x)
  obtain ⟨s,hs,e⟩ := L.list_mean_value P (fun _ => Q) F
  refine ⟨s,hs,?_⟩
  dsimp only
  rw [polarize]
  let S := rest L (P.mix Q s hs)
  have omitted (i : Fin n) : L.without (fun _ => P.mix Q s hs) i = S := by
    simp [S, rest, ListParams.without, Finset.sum_const, Finset.card_erase_of_mem]
  change (L.list (fun _ => Q)).E F - (L.list (fun _ => P)).E F =
    Q.E (fun t => L.d * S.E (fun a => F (a+t/L.d))) -
    P.E (fun t => L.d * S.E (fun a => F (a+t/L.d)))
  rw [e, Q.mul, P.mul, Q.swap S (fun t a => F (a+t/L.d)),
    P.swap S (fun t a => F (a+t/L.d))]
  simp only [omitted, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    FiniteLaw.sub]
  have hn := (L.hd.trans_le L.hn).ne'
  field_simp

theorem update_change (L : ListParams n) (P Q : FiniteLaw) {q : ℝ} (hq : 0 < q) (J : Jet) :
    ∃ s : ℝ, ∃ hs : s ∈ Set.Icc (0:ℝ) 1,
      action (update q hq (base L Q) (base L Q)) (update q hq (base L P) (base L P)) J =
        action Q P (response L.d q L.hd hq (rest L (P.mix Q s hs))
          (mid (base L P) (base L Q)) J (J.scale (-1))) := by
  obtain ⟨s,hs,e⟩ := pair_change L P Q (fun x y => J.val (out q x y))
  refine ⟨s,hs,?_⟩
  simp only [action, response, Jet.scale, neg_one_mul, sub_neg_eq_add]
  exact e

end SparseLaw.Slope
