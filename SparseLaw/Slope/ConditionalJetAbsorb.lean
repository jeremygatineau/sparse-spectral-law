module

public import SparseLaw.Slope.ConditionalJetCompare
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! # Uniform comparison of fixed points in the weighted moment norm -/
open MeasureTheory Set Finset
open scoped NNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet
open Stationary.Tree AmplitudeEdge Parameters

private lemma absorb {n : ℕ} {θ τ h C : ℝ} (p : 0 < θ) (t : 0 < τ)
    {u v : ℕ → ℝ} (a : ∀ i, 0 ≤ u i)
    (b : weighted θ n v ≤ (1-2*τ)*weighted θ n u)
    (e : ∀ j ≤ n, u (2*j+2) ≤ v (2*j+2) + τ*u (2*j+2) + C*h) :
    u (2*n+2) ≤ ((∑ j ∈ range (n+1), θ^j)*C/(τ*θ^n))*h := by
  have w : θ^n*u (2*n+2) ≤ weighted θ n u :=
    single_le_sum (f := fun j => θ^j*u (2*j+2))
      (fun j _ => mul_nonneg (by positivity) (a _)) (mem_range.mpr (Nat.lt_succ_self _))
  have f : weighted θ n u ≤ ∑ j ∈ range (n+1),
      (θ^j*v (2*j+2) + τ*(θ^j*u (2*j+2)) + θ^j*(C*h)) := by
    refine sum_le_sum fun j hj => ?_
    exact (mul_le_mul_of_nonneg_left (e j (Nat.lt_succ_iff.mp (mem_range.mp hj)))
      (pow_pos p j).le).trans_eq (by ring)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_mul] at f
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  unfold weighted at w b f
  linarith only [mul_le_mul_of_nonneg_left w t.le,b,f]

def charges (D : ℝ≥0) (M K : ℝ) (p : ℕ) :=
  let A := (budget D (2*p) p + 1)*M^2
  A + (priceBound D 1 * ((sideCost D true p+1)*M) + K*(A*M))

lemma charges_bound (D : ℝ≥0) {M K : ℝ} (m : 0 ≤ M) (k : 0 ≤ K) (p : ℕ) :
    let A := (budget D (2*p) p + 1)*M^2
    A ≤ charges D M K p ∧
    priceBound D 1 * ((sideCost D true p+1)*M) + K*(A*M) ≤ charges D M K p := by
  have u := budget_nn D (2*p) p
  have v := side_nn D true p
  unfold charges priceBound
  dsimp
  exact ⟨le_add_of_nonneg_right (by positivity),le_add_of_nonneg_left (by positivity)⟩

theorem fixed_comparison (D : ℝ≥0) (cap : 1 < (D:ℝ)) (n : ℕ)
    {M K : ℝ} (m : 0 ≤ M) (k : 0 ≤ K) :
    ∃ η > (0:ℝ), ∃ L > (0:ℝ), ∀ (P : Parameters), P.d ≤ D →
    ∀ x ∈ widths D, ∀ y ∈ widths D, ∀ t ∈ Icc (0:ℝ) η, ∀ r ≥ (0:ℝ),
    |t-r| ≤ K*|x-y| → ∀ Y Z : Forest Label → ℝ, Measurable Y → Measurable Z →
    (∀ᵐ z ∂P.env, 0 ≤ Y z) → (∀ᵐ z ∂P.env, 0 ≤ Z z) →
    (∫ w, (Y-Z) w ∂P.env) = 0 →
    Y =ᵐ[P.env] P.iterate x t Y → Z =ᵐ[P.env] P.iterate y r Z →
    MemLp Y (2*(2*n+2) : ℕ) P.env → MemLp Z (2*(2*n+2) : ℕ) P.env →
    lpNorm Y (2*(2*n+2) : ℕ) P.env ≤ M → lpNorm Z (2*(2*n+2) : ℕ) P.env ≤ M →
    lpNorm (Y-Z) (2*n+2 : ℕ) P.env ≤ L*|x-y| := by
  obtain ⟨θ,τ,p,h,_,u⟩ := direct D cap n
  let C := 1 + ∑ j ∈ range (n+1), charges D M K (2*j+2)
  have nn (j) : 0 ≤ charges D M K j :=
    (mul_nonneg (add_nonneg (budget_nn _ _ _) zero_le_one) (sq_nonneg _)).trans
      (charges_bound D m k j).1
  have cp : 0 < C := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => nn _)
  have cb (j : ℕ) (l : j ≤ n) : charges D M K (2*j+2) ≤ C :=
    (single_le_sum (f := fun i => charges D M K (2*i+2)) (fun i _ => nn _)
      (mem_range.mpr (Nat.lt_succ_of_le l))).trans (le_add_of_nonneg_left zero_le_one)
  have sp : 0 < ∑ j ∈ range (n+1), θ^j :=
    sum_pos (fun j _ => pow_pos p j) (nonempty_range_iff.mpr (by omega))
  refine ⟨τ/C,by positivity,(∑ j ∈ range (n+1), θ^j)*C/(τ*θ^n),by positivity,?_⟩
  intro P d x hx y hy t ht r hr l Y Z a b v w z X W f g F G
  have mv (j : ℕ) (hj : j ≤ 2*(2*n+2)) : (j:ENNReal) ≤ (2*(2*n+2) : ℕ) := by exact_mod_cast hj
  have lo := mv (2*n+2) (by omega)
  have e := u P d x hx _ (a.sub b) z ((f.mono_exponent lo).sub (g.mono_exponent lo))
  refine absorb p h (fun _ => lpNorm_nonneg) e ?_
  intro j hj
  let q := 2*j+2
  have le : 2*q ≤ 2*(2*n+2) := by unfold q; omega
  have J := P.compare (j := j) d hx hy ht.1 hr a b v w z X W
    (f.mono_exponent (mv (2*q) le)) (g.mono_exponent (mv (2*q) le))
  have U := (lpNorm_mono_nat le f).trans F
  have V := (lpNorm_mono_nat le g).trans G
  have R := (lpNorm_mono_nat (show q ≤ 2*(2*n+2) by omega) g).trans G
  let A := budget D (2*q) q + 1
  have A0 : 0 ≤ A := add_nonneg (budget_nn _ _ _) zero_le_one
  have S := side_nn D true q
  have T : 0 ≤ priceBound D 1 := by unfold priceBound; positivity
  have E := charges_bound D m k q
  have H := cb j hj
  refine J.trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · rw [← mul_assoc A,← mul_assoc t]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ lpNorm_nonneg U 2) A0).trans (E.1.trans H)) ht.1).trans
        ((le_div_iff₀ cp).mp ht.2)) lpNorm_nonneg
  · have v' : 0 ≤ lpNorm Z (2*q : ℕ) P.env := lpNorm_nonneg
    have w' : 0 ≤ lpNorm Z q P.env := lpNorm_nonneg
    calc
      _ ≤ priceBound D 1 * |x-y| * ((sideCost D true q+1) * M) +
          K*|x-y| * (A * (M^2*M)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left R (by positivity)) (by positivity))
          (mul_le_mul l (mul_le_mul_of_nonneg_left
            (mul_le_mul (pow_le_pow_left₀ v' V 2) R w' (by positivity)) A0)
            (by positivity) (by positivity))
      _ ≤ _ := le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
        (E.2.trans H) (abs_nonneg _))

end SparseLaw.Slightly.ConditionalJet
