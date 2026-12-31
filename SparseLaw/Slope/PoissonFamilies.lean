module

public import SparseLaw.Slope.PoissonAtDerivative

@[expose] public section


/-! # The log transition and the radial mass as differentiable families -/
open MeasureTheory Real
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Weak Chart
variable {d B q : ℝ} {n : ℕ} (h : 1 < d) (p : 0 < q) (b : 0 < B)

def logFamily (f : UnitTest n) (r s : ℝ) (h : 1 < d) (p : 0 < q) (b : 0 < B) :
    Family d B q (n+2) where
  F k y := logRead f.k.val k d r s y
  M k ps := lengthBound n k d B q r s ps
  hd := h
  meas k t y a := by
    intro Ω _ w z _ m u v
    exact log_meas h b a p f t r (measurable_const (a := s)) m u v
  next k t y a z u v := log_next h p b a f t r s u v
  bound k ps l t y a z u v := fixed_bound h p b a ps l t f r s u v
  base y a z u v i μ _ l := by
    obtain ⟨w,j⟩ := mark_int (zero_lt_one.trans h) u v l i
    exact log_base_int (s := fun _ => s) (p.trans (max_lt_iff.mp a).2) f
      (addMark_meas d i z) (.of_forall (addMark_nn (zero_lt_one.trans h) u v i)) w j
      (integrable_const _)

def radialFamily (N : ℕ) (h : 1 < d) (b : 0 < B) : Family d B q N where
  F k y := radialRead k d y
  M k ps := B^k*ratioCost (2^(k+ranks (positions ps))) (k+ranks (positions ps))*norms (positions ps)
  hd := h
  meas k _ y a := radial_meas h b a k
  next k _ y a z u v := radial_next h b a k u v
  bound k ps _ _ y a z u v := assigned_radial ps h u v b a k
  base y a z u v i μ _ _ := by
    have t := addMark_nn (zero_lt_one.trans h) u v i
    exact .of_bound (radial_meas h b a 0 (measurable_const (a := 0))
      (addMark_meas _ _ _) (fun x => (t x).1) (fun x => (t x).2)).aestronglyMeasurable _
      (.of_forall fun x => assigned_radial [] h (t x).1 (t x).2 b a 0)

end SparseLaw.Slope.LogInsert.Inward
