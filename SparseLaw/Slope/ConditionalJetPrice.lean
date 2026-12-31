module

public import SparseLaw.Slope.ConditionalJetInduction
public import SparseLaw.Tools.BoundedSlopes

@[expose] public section


/-! # Uniform divided differences of the length multiplier

For u=1/(dq), expand the quotient of u^(m+1) by peeling off one
power at the anchor. Its factor u(a) absorbs the new term because
d s/(dq(a)-1) ≤ 8 D/3. No estimate depends on m.
-/
open MeasureTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet
open Stationary.Tree Parameters

private lemma weaken {C B : ℝ} {k : ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    (h : BddSlopes C k s f) (b : C ≤ B) : BddSlopes B k s f := by
  induction k generalizing s f with
  | zero => exact fun x hx => (h.bound x hx).trans b
  | succ k ih => exact ⟨fun x hx => (h.bound x hx).trans b,fun x hx => ih (h.2 x hx)⟩

private lemma scale {C a : ℝ} {k : ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    (h : BddSlopes C k s f) (p : 0 ≤ a) : BddSlopes (a*C) k s (fun x => a*f x) := by
  have v {s : Set ℝ} {f : ℝ → ℝ} {k : ℕ} (h : BddSlopes C k s f) (x) (hx : x ∈ s) :
      |a*f x| ≤ a*C := by
    rw [abs_mul,abs_of_nonneg p]
    exact mul_le_mul_of_nonneg_left (h.bound x hx) p
  induction k generalizing s f with
  | zero => exact v h
  | succ k ih =>
    refine ⟨v h,fun x hx => (ih (h.2 x hx)).congr ?_⟩
    intro y _
    simp only [slope_def_field]
    ring

private lemma constant {C a : ℝ} {k : ℕ} {s : Set ℝ} (h : |a| ≤ C) :
    BddSlopes C k s (fun _ => a) := by
  induction k generalizing s a with
  | zero => exact fun _ _ => h
  | succ k ih =>
    refine ⟨fun _ _ => h,fun x _ => ?_⟩
    rw [show _root_.slope (fun _ : ℝ => a) x = fun _ => 0 by ext; simp [slope_def_field]]
    exact ih (by simpa using (abs_nonneg _).trans h)

def power (P : Parameters) (n : ℕ) (x : ℝ) := (P.d*(1-P.s*x))⁻¹^n

lemma power_slopes {D : ℝ} {P : Parameters} (cap : P.d ≤ D)
    (k n : ℕ) {s : Set ℝ} (h : s ⊆ widths D) :
    BddSlopes ((8*D/3)^k) k s (power P n) := by
  have dp := P.dp
  have u := P.hs
  have d := dp.trans_le cap
  have a (x) (hx : x ∈ widths D) :=
    (purePower_bound P.hd cap u P.eq hx (le_refl 2)).1
  have q (x) (hx : x ∈ widths D) : 1 < P.d*(1-P.s*x) := by linarith only [a x hx,P.hd]
  have p (j : ℕ) : 1 ≤ (8*D/3)^j := one_le_pow₀ (by linarith [P.hd])
  have v (n : ℕ) (x) (hx : x ∈ widths D) : |power P n x| ≤ 1 := by
    have t := q x hx
    have g := zero_lt_one.trans t
    rw [power,abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ t.le)
  induction k generalizing n s with
  | zero => exact fun x hx => (v n x (h hx)).trans (p _)
  | succ k ih =>
    refine ⟨fun x hx => (v n x (h hx)).trans (p _),?_⟩
    intro x hx
    have b := zero_lt_one.trans (q x (h hx))
    let g := (P.d*(1-P.s*x))⁻¹
    have gp : 0 ≤ g := (inv_pos.mpr b).le
    have cost : P.d*P.s ≤ (8*D/3)*(P.d*(1-P.s*x)-1) := by
      have t := (Agenda.root_bounds (ε := P.d-1) u (by simpa using P.eq)).2
      rw [show 8*D/3 = D*(8/3) by ring,mul_assoc]
      exact mul_le_mul cap (by linarith only [t,a x (h hx)]) u.le d.le
    have margin : g*((8*D/3)^(k+1)) + (g*(P.d*P.s))*((8*D/3)^k) ≤ (8*D/3)^(k+1) := by
      rw [mul_assoc g,← mul_add,inv_mul_le_iff₀ b,pow_succ]
      linarith only [mul_le_mul_of_nonneg_right cost (by positivity : 0 ≤ (8*D/3)^k)]
    induction n with
    | zero =>
      rw [show _root_.slope (power P 0) x = fun _ => 0 by ext; simp [power,slope_def_field]]
      exact constant (by simp; positivity)
    | succ n rec =>
      have r := (scale rec gp).add (scale
        (ih (n+1) (s := s \ {x}) (fun _ hy => h hy.1)) (mul_nonneg gp (mul_pos dp u).le))
      apply (weaken r margin).congr
      intro y hy
      have l := zero_lt_one.trans (q y (h hy.1))
      have z : y-x ≠ 0 := sub_ne_zero.mpr hy.2
      simp only [slope_def_field,power,pow_succ,g]
      have bx := pos_of_mul_pos_right b dp.le
      have ly := pos_of_mul_pos_right l dp.le
      field_simp
      ring

end SparseLaw.Slightly.ConditionalJet
