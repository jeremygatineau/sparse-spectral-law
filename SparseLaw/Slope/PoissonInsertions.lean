module

public import SparseLaw.Slope.PoissonSlice

@[expose] public section


/-! # Successive signed insertions with exactly the sum of the ranks -/
open MeasureTheory Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Chart Weak
variable {I : Type} [DecidableEq I] {f g : (I → ℝ) → ℝ} {M : ℝ} {n k : ℕ}

def put (P : LogPair) (i : I) (f : (I → ℝ) → ℝ) (x : I → ℝ) :=
  P.applyDiff (fun t => f ((marks I).move i x t))

lemma trim (h : (marks I).Bound (n+k) M f) : (marks I).Bound n M f := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih h.lower

lemma bounded_int (h : (marks I).Bound n M f) (i : I) (x : I → ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun t => f ((marks I).move i x t)) μ :=
  .of_bound (slice h i x).smooth.continuous.aestronglyMeasurable M
    (.of_forall (slice h i x).val)

lemma put_deriv (P : LogPair) (i j : I) (a : (marks I).Partial j f g)
    (b : (marks I).Bound n M g) (c : (marks I).Bound k M f) :
    (marks I).Partial j (put P i f) (put P i g) := by
  intro x _
  let F (u t : ℝ) := f ((marks I).move i ((marks I).move j x u) t)
  let G (u t : ℝ) := g ((marks I).move i ((marks I).move j x u) t)
  have d (u t : ℝ) : HasDerivAt (fun v => F v t) (G u t) u := by
    simp only [F,G,commute i j]
    exact slice_deriv a _ u
  have v := P.integral_deriv (f := F) (g := G) (C := M)
    (fun u => (slice c i _).smooth.continuous) (fun u => (slice b i _).smooth.continuous)
    (fun u t => b.val _ trivial) d 0 (bounded_int c _ _ _) (bounded_int c _ _ _)
  simpa only [G,base] using! v

theorem put_bound (P : LogPair) (i : I) (h : (marks I).Bound (n+2+k) M f) :
    (marks I).Bound k (M * ‖P.delta n‖) (put P i f) := by
  induction k generalizing f with
  | zero =>
    refine ⟨fun x _ => P.test (slice h i x),fun j x _ => ?_⟩
    have t (μ : Measure ℝ) [IsProbabilityMeasure μ] :
        ContinuousAt (fun u => ∫ z, f ((marks I).move i ((marks I).move j x u) z) ∂μ) 0 := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => M)
        (.of_forall fun u => (bounded_int h _ _ _).aestronglyMeasurable)
        (.of_forall fun u => .of_forall fun z => h.val _ trivial) (integrable_const _) ?_
      refine .of_forall fun z => ?_
      simp_rw [commute i j]
      exact (slice h j _).smooth.continuous.continuousAt
    exact (t P.ν).sub (t P.μ)
  | succ k ih =>
    have y := h
    unfold Bound at y ⊢
    rw [← Nat.add_assoc] at y
    rw [Jet] at y ⊢
    refine ⟨fun x _ => P.test (slice (trim h) i x),fun j => ?_⟩
    obtain ⟨g,d,b⟩ := y.2 j
    exact ⟨_,put_deriv P i j d b h,ih b⟩

structure Position (I : Type) where
  index : I
  pair : LogPair
  rank : ℕ

def insertAll : List (Position I) → ((I → ℝ) → ℝ) → ((I → ℝ) → ℝ)
  | [], f => f
  | p::ps, f => insertAll ps (put p.pair p.index f)

theorem insert_bound (ps : List (Position I))
    (h : (marks I).Bound ((ps.map (fun p => p.rank+2)).sum+k) M f) :
    (marks I).Bound k (M*(ps.map (fun p => ‖p.pair.delta p.rank‖)).prod) (insertAll ps f) := by
  induction ps generalizing f M with
  | nil => simpa [insertAll] using h
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons] at h
    rw [Nat.add_assoc] at h
    simp only [insertAll,List.map_cons,List.prod_cons,← mul_assoc]
    exact ih (put_bound p.pair p.index h)

end SparseLaw.Slope.LogInsert.Inward
