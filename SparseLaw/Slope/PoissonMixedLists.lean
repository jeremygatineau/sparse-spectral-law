module

public import SparseLaw.Slope.PoissonSpeedInsert

@[expose] public section


/-! # Fixed-list form of the mixed estimate in the completed test norms -/
open MeasureTheory Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Chart Weak Slightly
variable {I : Type} [DecidableEq I] {d R S B q y r D : ℝ} {n k : ℕ}
  (h : 1 < d) (u : 0 ≤ R) (v : 0 ≤ S) (A C : Finset I)
  (b : 0 < B) (a : interior d B q y) (ps : List (Position I))

omit [DecidableEq I] in
lemma norms_nn : 0 ≤ norms ps := List.prod_nonneg (by
  simp only [List.mem_map]
  rintro _ ⟨_,_,rfl⟩
  exact norm_nonneg _)

include h u v b a in
theorem mixed_radial (x : I → ℝ) :
    |insertAll ps (fun w => iteratedDeriv k (fun z =>
      pile d R A (z,w)*pile d S C (z,w) / denom d (d-1) R S A C (z,w)) y) x| ≤
        B^k*ratioCost (2^(k+ranks ps)) (k+ranks ps)*norms ps := by
  have g := radial_jet (e := d-1) (B := B) A C (zero_lt_one.trans h) u v (k+ranks ps)
  have l := speed_slice b a (g.cut (fun x => q ≤ price (d-1) x.1))
  exact (insert_bound (k := 0) ps l).val x trivial

include h u v b a in
theorem mixed_lists (p : 0 < q) (i : 0 < r) (j : r < 1)
    (g : (d-1)/(1-r)/B/q ≤ D) (l : ∀ x, 0 < pile d R A x)
    (z : 1 ≤ k+ranks ps) (t : k+ranks ps ≤ n+2) (f : UnitTest n) (x : I → ℝ) :
    ∀ᵐ s ∂expo, |insertAll ps (fun w => iteratedDeriv k (fun y =>
      anti f.k.val (output d r s (pile d R A (y,w)) (pile d S C (y,w)) y)) y) x| ≤
        B^k*major (n+1) (budget (n+1) D) s*norms ps := by
  filter_upwards [expo_pos] with s m
  have c := mixed_test (B := B) h p u v A C l (n+1) r s _ f.unit
  exact (mixed_insert b a c ps z t x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (major_bound h b p i j m g _) (by positivity)) (norms_nn ps))

end SparseLaw.Slope.LogInsert.Inward
