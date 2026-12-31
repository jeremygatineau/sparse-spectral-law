module

public import SparseLaw.Slope.PoissonMarked

@[expose] public section


/-! # Uniform mixed derivative bounds for normalized weights and log outputs -/
open Real
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
namespace Chart
variable {X I : Type} {D : Chart X I} {n : ℕ} {w f : X → ℝ} {C : ℝ}

def ratioCost (C : ℝ) : ℕ → ℝ
  | 0 => C
  | n+1 => ratioCost C n + 2^n*(ratioCost C n*ratioCost C n)

lemma Jet.ratio (h : D.Jet (fun x => C*w x) n f) (k : D.Jet (fun x => C*w x) n w)
    (p : ∀ x, D.valid x → 0 < w x) :
    D.Bound n (ratioCost C n) (fun x => f x/w x) := by
  induction n generalizing f with
  | zero =>
    refine ⟨?_,fun i x a => (h.cont i x a).div (k.cont i x a) (by rw [D.base]; exact (p x a).ne')⟩
    intro x a
    rw [abs_div,abs_of_pos (p x a)]
    exact (div_le_iff₀ (p x a)).mpr (h.val x a)
  | succ n ih =>
    have l := k.lower
    have t := ih h.lower l
    rw [Jet] at h k
    unfold Bound
    rw [Jet]
    refine ⟨fun x a => (t.val x a).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (mul_self_nonneg _))),fun i => ?_⟩
    obtain ⟨u,d,b⟩ := h.2 i
    obtain ⟨z,e,r⟩ := k.2 i
    refine ⟨_,?_,(ih b l).add (t.mul (ih r l)).neg⟩
    intro x a
    have m := p x a
    have j := (d x a).div (e x a) (by rw [D.base]; exact m.ne')
    rw [D.base] at j
    convert j using 1
    field_simp
    ring

lemma Jet.log (k : D.Jet (fun x => C*w x) (n+1) w)
    (p : ∀ x, D.valid x → 0 < w x) (i : I) :
    ∃ g, D.Partial i (fun x => Real.log (w x)) g ∧ D.Bound n (ratioCost C n) g := by
  have a := k.lower
  rw [Jet] at k
  obtain ⟨g,d,h⟩ := k.2 i
  refine ⟨_,fun x b => ?_,h.ratio a p⟩
  simpa only [D.base] using! (d x b).log (by rw [D.base]; exact (p x b).ne')

end Chart
open Chart
variable {I : Type} [DecidableEq I] {e B d R S : ℝ} (A C : Finset I)
def denom (d e R S : ℝ) (A C : Finset I) (x : State I) :=
  price e x.1 + pile d R A x*pile d S C x

variable (h : 0 < d) (r : 0 ≤ R) (s : 0 ≤ S)
include h r s

lemma denom_pos (x : State I) (a : (chart I e B).valid x) : 0 < denom d e R S A C x :=
  add_pos_of_pos_of_nonneg a.1 (mul_nonneg (pile_nn h r A x) (pile_nn h s C x))

lemma denom_jet (n : ℕ) :
    (chart I e B).Jet (fun x => 2^n*denom d e R S A C x) n (denom d e R S A C) := by
  refine ((price_jet n).add ((pile_jet h r A n).mul (pile_jet h s C n))).mono ?_
  intro x p
  unfold denom
  rw [mul_add]
  exact add_le_add_left (le_mul_of_one_le_left p.1.le (one_le_pow₀ (by norm_num))) _

theorem radial_jet (n : ℕ) :
    (chart I e B).Bound n (ratioCost (2^n) n)
      (fun x => pile d R A x*pile d S C x / denom d e R S A C x) := by
  apply Jet.ratio _ (denom_jet A C h r s n) (denom_pos A C h r s)
  exact ((pile_jet h r A n).mul (pile_jet h s C n)).mono (fun x p =>
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left p.1.le) (by positivity))

theorem marked_jet (a : ∀ x, 0 < pile d R A x) (n : ℕ) (i : Option I) :
    ∃ g, (chart I e B).Partial i (fun x => log (pile d R A x) - log (denom d e R S A C x)) g ∧
      (chart I e B).Bound n (ratioCost 1 n + ratioCost (2^(n+1)) n) g := by
  have k : (chart I e B).Jet (fun x => 1*pile d R A x) (n+1) (pile d R A) := by
    simp only [one_mul]
    exact pile_jet h r A _
  obtain ⟨f,u,l⟩ := k.log (fun x _ => a x) i
  obtain ⟨g,v,b⟩ := (denom_jet (e := e) (B := B) A C h r s (n+1)).log (denom_pos A C h r s) i
  exact ⟨_,fun x p => (u x p).add (v x p).neg,l.add b.neg⟩

end SparseLaw.Slope.LogInsert.Inward
