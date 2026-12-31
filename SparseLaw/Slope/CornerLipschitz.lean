module

public import SparseLaw.Slope.CornerAbsorb

@[expose] public section


/-! # Uniform Lipschitz control of the ratio of the radial and mean observables -/
open MeasureTheory Set Real
open scoped NNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner

def lip (M : ℝ) := 10*cost M*(1+8*cost M)*(128*large M+1)

variable {d : ℝ≥0} {D M : ℝ} {T : Bool → Trial d D}

lemma cost_small (m : 1 ≤ M) (l : z T*large M ≤ 1/128) : z T*cost M ≤ 1/8 := by
  have a := cost_ge m
  have j : cost M ≤ large M :=
    le_mul_of_one_le_left (zero_le_one.trans a) (by linarith : 1 ≤ 80*M)
  linarith only [mul_le_mul_of_nonneg_left j (zp T).le,l]

namespace Coupled
variable (C : Coupled T)

lemma estimates (b : Bounds T M) (l : z T*large M ≤ 1/128) :
    C.a ≤ 128*large M*h T ∧ B T ≤ 8*cost M*(h T+C.a) := by
  have m := b.one
  have n := zero_le_one.trans m
  have w := hp T
  have p := C.ap
  have o := Trial.sp (T true).hd
  have t := Trial.sl (T true).hd
  have k := cost_ge m
  have k0 := zero_le_one.trans k
  have j := delta_lip b (cost_small m l) (C.scalar b).1
  have r := b.small
  have v := (zp T).le
  have y := zero_le_one.trans (large_ge m)
  let x := large M*h T
  let e := large M*(h T+z T*C.a)
  have a : 0 ≤ x := mul_nonneg y w
  have d0 : x ≤ e := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg v p)) y
  refine ⟨?_,j.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_of_le_one_left p r)) (by positivity))⟩
  rw [mul_assoc]
  refine absorb_energy o t p (lead_pos T) (lead_bound T) (squared_gap T) a (a.trans d0)
    l ?_ d0 (by unfold e; exact le_of_eq (by ring))
  have c := C.off_rms b
  have a' := C.gap_rms b
  rw [C.energy b]
  refine add_le_add (mul_le_mul_of_nonneg_left (c.bound.trans
    (pow_le_pow_left₀ c.pos (add_le_add le_rfl ?_) _)) (sub_nonneg.mpr t))
    (mul_le_mul_of_nonneg_left (a'.bound.trans
      (pow_le_pow_left₀ a'.pos (add_le_add le_rfl ?_) _)) o.le)
  · have i : √M ≤ M := Real.sqrt_le_iff.mpr ⟨n,by nlinarith⟩
    have P := mul_le_mul_of_nonneg_right i (mul_nonneg o.le w)
    have Q := mul_le_mul_of_nonneg_left k (mul_nonneg n (mul_nonneg o.le w))
    unfold large
    linarith only [P,Q,mul_nonneg n (mul_nonneg o.le w)]
  · have A : 0 ≤ h T+z T*C.a := by positivity
    have R := le_mul_of_one_le_left A k
    have J := mul_le_of_le_one_left w t
    unfold e large
    linarith only [mul_le_mul_of_nonneg_left j n,mul_le_mul_of_nonneg_left R n,
      mul_le_mul_of_nonneg_left J n,mul_nonneg n A]

include C in
lemma ratio_gap (b : Bounds T M) (l : z T*large M ≤ 1/128) :
    |(T true).ratio-(T false).ratio| ≤ lip M*h T := by
  have i := (b.low true)
  have j := (b.low false)
  have p : 0 < (T true).lambda := by linarith only [i]
  have q : 0 < (T false).lambda := by linarith only [j]
  let A := cost M*(C.a+B T+h T)
  obtain ⟨u,v⟩ := C.scalar b
  have n : 0 ≤ A := (abs_nonneg _).trans u
  have w : |(T true).theta/(T true).lambda-(T false).theta/(T false).lambda| ≤ 10*A := by
    rw [show (T true).theta/(T true).lambda-(T false).theta/(T false).lambda =
      ((T true).theta-(T false).theta)/(T true).lambda -
        (T false).theta*((T true).lambda-(T false).lambda)/
          ((T true).lambda*(T false).lambda) by field_simp; ring]
    apply (abs_sub _ _).trans
    rw [abs_div,abs_div,abs_mul,abs_of_pos p,abs_of_pos (mul_pos p q),
      abs_of_nonneg (T false).theta_bounds.1]
    exact (add_le_add (div_le_div₀ n v (by norm_num) i)
      (div_le_div₀ (mul_nonneg two_pos.le n) (mul_le_mul (T false).theta_bounds.2 u
        (abs_nonneg _) two_pos.le) (by norm_num)
        (mul_le_mul i j (by norm_num) p.le))).trans_eq (by ring)
  apply w.trans
  obtain ⟨m,j'⟩ := C.estimates b l
  have k := zero_le_one.trans (cost_ge b.one)
  have a : C.a+B T+h T ≤ (1+8*cost M)*(128*large M+1)*h T := by
    linarith only [m,j',mul_le_mul_of_nonneg_left m k]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a k)
    (by norm_num : (0:ℝ) ≤ 10)).trans_eq (by unfold lip; ring)

end Coupled
end SparseLaw.Slope.Survival.Corner
