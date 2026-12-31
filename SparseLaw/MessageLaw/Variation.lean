module

public import SparseLaw.MessageLaw.Lists
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section


/-! # First variation of a Bernoulli list -/

noncomputable section
namespace SparseLaw.MessageLaw.ListParams
open Finset FiniteLaw

variable {n : ℕ} (L : ListParams n) (P : FiniteLaw) (X : Fin n → FiniteLaw)
  (f : ℝ → ℝ)

lemma E_add_slot_mix (B Q : FiniteLaw) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (B + L.slot (P.mix Q s hs)).E f =
      (1-s)*(B + L.slot P).E f + s*(B + L.slot Q).E f := by
  simp only [E_add, E_slot, E_mix, FiniteLaw.add, FiniteLaw.mul]
  ring

lemma E_add_slot_sub (B Q : FiniteLaw) :
    (B + L.slot Q).E f - (B + L.slot P).E f =
      (L.d/n)*B.E (fun a => Q.E (fun x => f (a+x/L.d)) - P.E (fun x => f (a+x/L.d))) := by
  simp only [E_add, E_slot, FiniteLaw.add, FiniteLaw.mul, FiniteLaw.sub]
  ring

/-- Extend the expectation to the real line by affine interpolation in each
slot. The extension also gives derivatives at both endpoints. -/
lemma exists_hasDerivAt_partial (S : Finset (Fin n)) (B : FiniteLaw) :
    ∃ F : ℝ → ℝ, ∀ s : ℝ, ∀ hs : s ∈ Set.Icc (0:ℝ) 1,
      F s = (B + ∑ i ∈ S, L.slot (P.mix (X i) s hs)).E f ∧
      HasDerivAt F ((L.d/n)*∑ i ∈ S,
        (B + ∑ j ∈ S.erase i, L.slot (P.mix (X j) s hs)).E
          (fun a => (X i).E (fun x => f (a+x/L.d)) - P.E (fun x => f (a+x/L.d)))) s := by
  induction S using Finset.induction_on generalizing B with
  | empty =>
    refine ⟨fun _ => B.E f, fun s _ => ?_⟩
    simp only [sum_empty, add_zero, mul_zero, true_and]
    exact hasDerivAt_const s _
  | @insert i S hi ih =>
    obtain ⟨F,hF⟩ := ih (B + L.slot P)
    obtain ⟨G,hG⟩ := ih (B + L.slot (X i))
    refine ⟨fun t => (1-t)*F t + t*G t, fun s hs => ?_⟩
    obtain ⟨eF,dF⟩ := hF s hs
    obtain ⟨eG,dG⟩ := hG s hs
    have ins (T : Finset (Fin n)) (ht : i ∉ T) (g : ℝ → ℝ) :
        (B + ∑ j ∈ insert i T, L.slot (P.mix (X j) s hs)).E g =
          (1-s)*(B + L.slot P + ∑ j ∈ T, L.slot (P.mix (X j) s hs)).E g +
          s*(B + L.slot (X i) + ∑ j ∈ T, L.slot (P.mix (X j) s hs)).E g := by
      rw [sum_insert ht]
      simp only [← add_assoc, add_right_comm B (L.slot _)]
      exact L.E_add_slot_mix P g _ (X i) s hs
    constructor
    · simp only [eF, eG, ins S hi]
    · have D := (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id' s)).mul dF).add
        ((hasDerivAt_id' s).mul dG)
      rw [sum_insert hi, erase_insert hi]
      let H (A : FiniteLaw) (T : Finset (Fin n)) (j : Fin n) :=
        (A + ∑ k ∈ T.erase j, L.slot (P.mix (X k) s hs)).E
          (fun a => (X j).E (fun x => f (a+x/L.d)) - P.E (fun x => f (a+x/L.d)))
      have rest : ∑ j ∈ S, H B (insert i S) j =
          (1-s)*(∑ j ∈ S, H (B + L.slot P) S j) +
          s*(∑ j ∈ S, H (B + L.slot (X i)) S j) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun j hj => ?_
        have hij : i ≠ j := by rintro rfl; contradiction
        unfold H
        rw [erase_insert_of_ne hij]
        exact ins _ (fun h => hi (mem_of_mem_erase h)) _
      convert D using 1
      rw [mul_add, ← L.E_add_slot_sub P f _ (X i), rest, eF, eG,
        add_right_comm B (L.slot P), add_right_comm B (L.slot (X i))]
      unfold H
      simp only [Pi.sub_apply]
      ring

lemma exists_hasDerivAt_blend :
    ∃ F : ℝ → ℝ, ∀ s : ℝ, ∀ hs : s ∈ Set.Icc (0:ℝ) 1,
      F s = (L.blend P X s hs).E f ∧
      HasDerivAt F ((L.d/n)*∑ i, (L.without (fun j => P.mix (X j) s hs) i).E
        (fun a => (X i).E (fun x => f (a+x/L.d)) - P.E (fun x => f (a+x/L.d)))) s :=
  L.exists_hasDerivAt_partial P X f univ (atom L.v L.hv)

@[simp] lemma blend_zero (h : (0:ℝ) ∈ Set.Icc (0:ℝ) 1) :
    L.blend P X 0 h = L.list (fun _ => P) := by
  unfold blend
  congr 1
  funext i
  ext g
  simp [E_mix]

@[simp] lemma blend_one (h : (1:ℝ) ∈ Set.Icc (0:ℝ) 1) :
    L.blend P X 1 h = L.list X := by
  unfold blend
  congr 1
  funext i
  ext g
  simp [E_mix]

lemma blend_mean_value {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) :
    ∃ s : ℝ, ∃ hs : s ∈ Set.Icc (0:ℝ) 1,
      (L.blend P X b hb).E f - (L.list (fun _ => P)).E f =
        b*(L.d/n)*∑ i, (L.without (fun j => P.mix (X j) s hs) i).E
          (fun a => (X i).E (fun x => f (a+x/L.d)) - P.E (fun x => f (a+x/L.d))) := by
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rcases hb.1.eq_or_lt with h | h
  · subst b
    exact ⟨0,h0,by simp⟩
  obtain ⟨F,hF⟩ := L.exists_hasDerivAt_blend P X f
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope F (deriv F) h
    (fun t ht => (hF t ⟨ht.1,ht.2.trans hb.2⟩).2.continuousAt.continuousWithinAt)
    (fun t ht => (hF t ⟨ht.1.le,ht.2.le.trans hb.2⟩).2.differentiableAt.hasDerivAt)
  have hs' : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le.trans hb.2⟩
  refine ⟨s,hs',?_⟩
  rw [(hF s hs').2.deriv, (hF b hb).1, (hF 0 h0).1, blend_zero, sub_zero,
    eq_div_iff h.ne'] at e
  rw [← e, mul_comm _ b, mul_assoc]

lemma list_mean_value :
    ∃ s : ℝ, ∃ hs : s ∈ Set.Icc (0:ℝ) 1,
      (L.list X).E f - (L.list (fun _ => P)).E f =
        (L.d/n)*∑ i, (L.without (fun j => P.mix (X j) s hs) i).E
          (fun a => (X i).E (fun x => f (a+x/L.d)) - P.E (fun x => f (a+x/L.d))) := by
  simpa only [blend_one, one_mul] using L.blend_mean_value P X f (b := 1) ⟨zero_le_one,le_rfl⟩

end SparseLaw.MessageLaw.ListParams
