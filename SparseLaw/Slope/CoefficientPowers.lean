module

public import SparseLaw.Slope.SmoothBound

@[expose] public section


/-! # Uniform derivatives of all positive powers of one signed coefficient

Write σ for the signed coefficient. On the positive branch take
h = 1−c−b and g = b. On the negative branch h = 1−b and g = 0.
In both cases h + g = 1−|σ|. Differentiation preserves the family
jᵐ σʲ hˡ gʳ with m ≤ l + r, up to linear combinations with coefficients
independent of j.
-/
open Real Set
noncomputable section
namespace SparseLaw.Slope.LogInsert

structure Factors where
  σ : ℝ → ℝ
  h : ℝ → ℝ
  g : ℝ → ℝ
  hn : ∀ x, 0 ≤ h x
  gn : ∀ x, 0 ≤ g x
  gap : ∀ x, h x + g x = 1 - |σ x|
  ds : ∀ x, HasDerivAt σ (σ x*(h x-g x)) x
  dh : ∀ x, HasDerivAt h (h x*(h x-1)) x
  dg : ∀ x, HasDerivAt g (g x*(1-g x)) x

namespace Factors
variable (P : Factors)

def term (j m l r : ℕ) (u : ℝ) :=
  (j:ℝ)^m * (P.σ u)^j * (P.h u)^l * (P.g u)^r

lemma value (j m l r : ℕ) (p : m ≤ l+r) (u : ℝ) :
    |P.term j m l r u| ≤ m.factorial := by
  let x := |P.σ u|
  let y := 1-x
  have a := P.hn u
  have b := P.gn u
  have t : P.h u + P.g u = y := P.gap u
  have n : 0 ≤ x := abs_nonneg _
  have k : 0 ≤ y := t ▸ add_nonneg a b
  have l' : P.h u ^ l * P.g u ^ r ≤ y ^ m := by
    refine le_trans ?_ (pow_le_pow_of_le_one k (sub_le_self _ n) p)
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ a (by linarith) _) (pow_le_pow_left₀ b
      (by linarith) _) (by positivity) (by positivity)
  have v : x^j ≤ exp (-((j:ℝ)*y)) := by
    rw [← mul_neg,Real.exp_nat_mul]
    exact pow_le_pow_left₀ n (by linarith only [add_one_le_exp (-y),show x = 1-y by unfold y; ring]) _
  have w := Real.pow_div_factorial_le_exp _ (show 0 ≤ (j:ℝ)*y by positivity) m
  have z : ((j:ℝ)*y)^m * exp (-((j:ℝ)*y)) ≤ m.factorial := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm (m.factorial:ℝ)]
    exact (div_le_iff₀ (by positivity)).mp w
  simp only [term,abs_mul,abs_pow,abs_of_nonneg a,abs_of_nonneg b,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)]
  change (j:ℝ)^m*x^j*P.h u^l*P.g u^r ≤ _
  rw [mul_assoc _ (P.h u^l)]
  refine (mul_le_mul_of_nonneg_left l' (by positivity : 0 ≤ (j:ℝ)^m*x^j)).trans ?_
  rw [show (j:ℝ)^m*x^j*y^m = ((j:ℝ)*y)^m*x^j by rw [mul_pow]; ring]
  exact (mul_le_mul_of_nonneg_left v (by positivity)).trans z

private lemma monomial {f : ℝ → ℝ} {x y : ℝ} (h : HasDerivAt f (f x*y) x) (n : ℕ) :
    HasDerivAt (fun u => (f u)^n) (n*(f x)^n*y) x := by
  refine (h.pow n).congr_deriv ?_
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one,pow_succ]; ring

def next (j m l r : ℕ) (u : ℝ) :=
  ((r:ℝ)-l)*P.term j m l r u + (P.term j (m+1) (l+1) r u +
    (l*P.term j m (l+1) r u + ((-1)*P.term j (m+1) l (r+1) u +
      (-(r:ℝ))*P.term j m l (r+1) u)))

lemma step (j m l r : ℕ) (u : ℝ) : HasDerivAt (P.term j m l r) (P.next j m l r u) u := by
  have a := (monomial (P.ds u) j).const_mul ((j:ℝ)^m)
  refine ((a.mul (monomial (P.dh u) l)).mul (monomial (P.dg u) r)).congr_deriv ?_
  simp only [next,term,pow_succ,Pi.mul_apply]
  ring

theorem uniform (n m l r : ℕ) (p : m ≤ l+r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (P : Factors) (j : ℕ), SmoothBound n (P.term j m l r) M := by
  induction n generalizing m l r with
  | zero =>
    exact ⟨m.factorial,by positivity,fun P j => SmoothBound.zero
      (continuous_iff_continuousAt.mpr fun u => (P.step j m l r u).continuousAt)
      (P.value j m l r p)⟩
  | succ n ih =>
    obtain ⟨A,a,h⟩ := ih m l r p
    obtain ⟨B,b,i⟩ := ih (m+1) (l+1) r (by omega)
    obtain ⟨C,c,k⟩ := ih m (l+1) r (by omega)
    obtain ⟨D,d,t⟩ := ih (m+1) l (r+1) (by omega)
    obtain ⟨E,e,w⟩ := ih m l (r+1) (by omega)
    let W := |(r:ℝ)-l| * A + (B+(|(l:ℝ)| * C+(|(-1:ℝ)| * D+|-(r:ℝ)| * E)))
    refine ⟨max m.factorial W,by positivity,fun P j => SmoothBound.step
      (fun u => (P.value j m l r p u).trans (le_max_left _ _)) (P.step j m l r) ?_⟩
    have g : SmoothBound n (P.next j m l r) W :=
      ((h P j).scale ((r:ℝ)-l)).add ((i P j).add (((k P j).scale l).add
        (((t P j).scale (-1)).add ((w P j).scale (-(r:ℝ))))))
    exact g.mono (le_max_right _ _)

end Factors
end SparseLaw.Slope.LogInsert
