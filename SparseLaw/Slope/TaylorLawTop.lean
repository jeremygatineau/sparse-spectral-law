module

public import SparseLaw.Slope.TaylorLawControl

@[expose] public section


/-! # Common inverse for the highest divided difference

After the speed change is removed, the whole leading term uses the
operator at the anchor price averaged on just the segment between
the anchor and final input laws. Intermediate nodes appear only in
the vector to which this operator is applied and the error. -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Nodes
open Weak
variable {S T I : Set ℝ} {J : Read} {N n k : ℕ} {M C D x z : ℝ}
    {P : ℝ → LogProb} {xs : List ℝ}

lemma dd_integrable (v : Valid S xs x) {f : ℝ → ℝ → ℝ}
    (h : ∀ y ∈ S, IntervalIntegrable (fun t => f t y) volume 0 1) :
    IntervalIntegrable (fun t => dd xs (f t) x) volume 0 1 := by
  induction xs generalizing S f with
  | nil => exact h x v
  | cons a xs ih =>
    refine ih v.2 (f := fun t => slope (f t) a) ?_
    intro y l
    simp only [slope_def_module]
    exact ((h y l.1).sub (h a v.1)).smul (y-a)⁻¹

structure Average (J : Read) (f : UnitTest n) (A : Law n →L[ℝ] Law n)
    (z : ℝ) (P Q : LogProb) : Prop where
  int : ∀ U V : LogProb, IntervalIntegrable
    (fun t => J 0 z (P.blend Q t) [U.pair V]) volume 0 1
  value : ∀ U V : LogProb, eval f (A ((U.pair V).delta n)) =
    ∫ t in (0:ℝ)..1, J 0 z (P.blend Q t) [U.pair V]

def direct (I : Set ℝ) : Axis I I :=
  ⟨id,fun _ h => h,1,abs_one.le,fun x _ y _ => by simp⟩

lemma top_bound (h : Mixed J (n+2) I C) (u : Controls J (n+2) I k M D)
    (d : 0 ≤ D) (p : Good M k I P) (r : xs.length = k) (b : 2*k ≤ n)
    (v : Valid I (z::xs) x) {f : UnitTest n} {A : Law n →L[ℝ] Law n}
    (j : ∀ y ∈ I,
      ∀ U V : LogProb, IntervalIntegrable
        (fun t => J 0 z ((P z).blend (P y) t) [U.pair V]) volume 0 1)
    (q : Average J f A z (P z) (P x)) :
    |(dd xs (alongLaw J 0 id P [] z 1) x - dd xs (alongLaw J 0 id P [] z 0) x) -
      eval f (A (dd (z::xs) (fun y => markLaw n (P y)) x))| ≤ k * (D*M) := by
  let F := fun t => dd xs (alongLaw J 0 id P [] z t) x
  let G := fun t => dd xs (fun y => alongD J 0 id P [] z t y y) x
  let H := fun t => dd xs (alongD J 0 id P [] z t x) x
  have l : 0+used []+2*(k+1) ≤ n+2 := by simp [used]; omega
  have a (t : ℝ) (t₀ : t ∈ Icc (0:ℝ) 1) : HasDerivWithinAt F (G t) (Icc 0 1) t :=
    law_deriv h (direct I) (by simp [used]) v t t₀
  have i : IntervalIntegrable G volume 0 1 := by
    refine dd_integrable v.2 (f := fun t y => alongD J 0 id P [] z t y y) ?_
    intro y m
    have w := j y m.1
    exact (w (P z) (P y)).const_mul (y-z)⁻¹
  have e : (∫ t in (0:ℝ)..1, G t) = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun _ t => (a _ t).continuousWithinAt)
      (fun _ t => (a _ (Ioo_subset_Icc_self t)).hasDerivAt (Icc_mem_nhds t.1 t.2)) i
  obtain ⟨c,U,V,_,g,w⟩ := contrast P z xs x
  have E : H = fun t => c • J 0 z ((P z).blend (P x) t) [U.pair V] := by
    funext t
    exact extra_value h ((direct I).freeze v.1) (fun y => (P z).blend (P y) t)
      P [] (by simp [used]) x z xs g x v.2.last
  have m : IntervalIntegrable H volume 0 1 := by rw [E]; exact (q.int U V).smul c
  have L : eval f (A (dd (z::xs) (fun y => markLaw n (P y)) x)) =
      ∫ t in (0:ℝ)..1, H t := by rw [w,map_smul,map_smul,q.value,E,intervalIntegral.integral_smul]
  change |F 1 - F 0 - _| ≤ _
  rw [L,← e,← intervalIntegral.integral_sub i m,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := k*(D*M)) ?_).trans_eq (by simp)
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  simpa only [r,size,List.map_nil,List.prod_nil,mul_one] using!
    law_error h u d (direct I) p l v r.le t (Ioc_subset_Icc_self ht)

end SparseLaw.Slope.LogInsert.Nodes
