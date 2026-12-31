module

public import SparseLaw.Slope.StarAverage

@[expose] public section


/-! # The radial secant in the original scale

The three live inputs cost s³, with ds ≥ d−1. The log price ratio
costs one power of d−1. The remaining two powers are exactly the
normalization of the radial tail.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.StarBound
open PoissonLaw Stationary Shared
local notation "E" => ENNReal.ofReal

def coeff (D l a b M : ℝ) :=
  exp (-(2*D))*keep D *rate D l a b*l/(8*max 1 (M^2))

variable {D l a b M x y : ℝ}

lemma coeff_pos (h : 1 < D) (p : 0 < l) (k : 0 < a) (v : a ≤ b) (M : ℝ) :
    0 < coeff D l a b M := by
  have := floor_pos p k v h
  unfold coeff keep rate
  positivity

private lemma cancel {d s F g : ℝ}
    (hd : 1 < d) (u : d ≤ D) (p : 0 < l) (k : 0 < a) (v : a ≤ b)
    (h : x < y) (j : d-1 ≤ d*s) (n : 0 ≤ F)
    (i : (y-x)^2/max 1 (M^2) ≤ clip ((jumps d:ℝ)*g)) (z : g ≤ (d-1)*(y-x)/l)
    (H : exp (-(2*d))*d^3/2 * (s^3*(keep D * (rate D l a b * clip ((jumps d:ℝ)*g))/4))
      ≤ F*g) :
    coeff D l a b M * (d-1)^2*(y-x) ≤ F := by
  have e := sub_pos.mpr hd
  have m := sub_pos.mpr h
  have r : 0 < rate D l a b := by have := floor_pos p k v (hd.trans_le u); unfold rate; positivity
  have e0 := exp_pos (-(2*D))
  have k0 : 0 < keep D := exp_pos _
  have h0 := le_trans e.le j
  have A : exp (-(2*D))*(d-1)^3/2 * (keep D*(rate D l a b*((y-x)^2/max 1 (M^2)))/4) ≤
      F*((d-1)*(y-x)/l) := by
    refine le_trans ?_ (H.trans (mul_le_mul_of_nonneg_left z n))
    rw [show exp (-(2*d))*d^3/2 * (s^3*(keep D * (rate D l a b * clip ((jumps d:ℝ)*g))/4)) =
      exp (-(2*d))*(d*s)^3/2 * (keep D * (rate D l a b * clip ((jumps d:ℝ)*g))/4) by ring]
    gcongr
  apply le_of_mul_le_mul_right _ (div_pos (mul_pos e m) p)
  refine le_trans (le_of_eq ?_) A
  unfold coeff
  field_simp; ring

theorem bound {d : ℝ≥0} (hd : 1 < (d:ℝ)) (u : (d:ℝ) ≤ D)
    (p : 0 < l) (k : 0 < a) (v : a ≤ b) (q : Fin 2 → Price)
    (L : l ≤ q 1) (j : (q 0:ℝ)-(q 1:ℝ) = ((d:ℝ)-1)*(y-x)) (h : x < y) (m : y-x ≤ M)
    (t : (liveLaw hd (q 0)).law.real (Icc a b)ᶜ ≤ keep D/12)
    {F : ℝ → ℝ} (T : ∀ i, Tendsto (regularized d (q i)) (𝓝[>] (0:ℝ)) (𝓝 (F (q i))))
    (n : F (q 1) ≤ F (q 0)) :
    coeff D l a b M * ((d:ℝ)-1)^2*(y-x) ≤ F (q 0)-F (q 1) := by
  have e := sub_pos.mpr hd
  have d0 := zero_lt_one.trans hd
  have c := sub_pos.mpr (chi_spec hd).1.2
  have i : (q 1:ℝ) < q 0 := sub_pos.mp (j.symm ▸ mul_pos e (sub_pos.mpr h))
  have z := log_pos ((one_lt_div (q 1).2.1).mpr i)
  have r := detect hd p L j h.le m
  obtain ⟨A,Z,B,H,U,K⟩ := selected_bound hd q T
  have G := averaged hd u p (L.trans i.le) k v B H (box_mass (U 0) t)
  have J := (mul_le_mul_right (mul_le_mul_right G (E (1-chi d)^3)) (weight d)).trans K
  rw [weight_eq,← ENNReal.ofReal_pow c.le,← ENNReal.ofReal_mul (pow_nonneg c.le 3),
    ← ENNReal.ofReal_mul (by positivity)] at J
  have A := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.mpr n) z.le)).mp J
  exact cancel hd u p k v h (by linarith [(chi_spec hd).2.2]) (sub_nonneg.mpr n) r.1 r.2 A

end SparseLaw.Slope.Survival.StarBound
