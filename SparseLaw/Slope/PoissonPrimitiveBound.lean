module

public import SparseLaw.Slope.PoissonInsertions

@[expose] public section


/-! # The first signed position absorbs the unbounded primitive -/
open MeasureTheory Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Chart Weak
variable {I : Type} [DecidableEq I] {f : (I → ℝ) → ℝ} {M : ℝ} {n k : ℕ}

lemma first_trim (h : (marks I).First (n+k) M f) : (marks I).First n M f := by
  intro i
  obtain ⟨g,d,b⟩ := h i
  exact ⟨_,d,trim b⟩

lemma put_first (P : LogPair) (i : I) (h : (marks I).First (n+1+k) M f) :
    (∀ x, |put P i f x| ≤ M*‖P.delta n‖) ∧
    (∀ j, ∃ g, (marks I).Partial j (put P i f) (put P i g) ∧
      (marks I).Bound (n+1+k) M g) := by
  obtain ⟨u,a,t⟩ := first_trim h i
  have m (x : I → ℝ) := P.primitive (slice_deriv a x) (slice t i x)
  refine ⟨fun x => (m x).2.2,?_⟩
  intro j
  obtain ⟨g,d,b⟩ := h j
  refine ⟨g,?_,?_⟩
  · intro x _
    let F (u t : ℝ) := f ((marks I).move i ((marks I).move j x u) t)
    let G (u t : ℝ) := g ((marks I).move i ((marks I).move j x u) t)
    have e (u t : ℝ) : HasDerivAt (fun v => F v t) (G u t) u := by
      simp only [F,G,commute i j]
      exact slice_deriv d _ u
    have v := P.integral_deriv (f := F) (g := G) (C := M)
      (fun u => continuous_iff_continuousAt.mpr fun t => (slice_deriv a _ t).continuousAt)
      (fun u => (slice b i _).smooth.continuous) (fun u t => b.val _ trivial) e 0
      (m _).1 (m _).2.1
    simpa only [G,base] using! v
  exact b

def ranks (ps : List (Position I)) := (ps.map (fun p => p.rank+2)).sum
def norms (ps : List (Position I)) := (ps.map (fun p => ‖p.pair.delta p.rank‖)).prod

lemma put_remaining (P : LogPair) (i : I)
    (h : (marks I).First (n+2+k) M f) :
    (marks I).First k (M*‖P.delta n‖) (put P i f) := by
  intro j
  have a : n+2+k = n+1+(k+1) := by omega
  rw [a] at h
  obtain ⟨g,t,b⟩ := (put_first (n := n) (k := k+1) P i h).2 j
  rw [← a] at b
  exact ⟨_,t,put_bound P i b⟩

theorem primitive_bound (ps : List (Position I)) (p : ps ≠ []) (r : ranks ps ≤ n+1)
    (h : (marks I).First n M f) (x : I → ℝ) :
    |insertAll ps f x| ≤ M*norms ps := by
  induction ps generalizing n M f with
  | nil => contradiction
  | cons a ps ih =>
    rw [show ranks (a::ps) = a.rank+2+ranks ps by simp [ranks]] at r
    rw [show norms (a::ps) = ‖a.pair.delta a.rank‖ * norms ps by simp [norms],← mul_assoc,insertAll]
    by_cases b : ps = []
    · subst ps
      have t : n = a.rank+1+(n-(a.rank+1)) := by omega
      rw [t] at h
      simpa [insertAll,norms] using (put_first (n := a.rank) a.pair a.index h).1 x
    have z : 2 ≤ ranks ps := by
      cases ps with
      | nil => contradiction
      | cons u us => simp only [ranks,List.map_cons,List.sum_cons]; omega
    have t : n = a.rank+2+(n-(a.rank+2)) := by omega
    rw [t] at h
    exact ih b (n := n-(a.rank+2)) (by omega) (put_remaining a.pair a.index h)

end SparseLaw.Slope.LogInsert.Inward
