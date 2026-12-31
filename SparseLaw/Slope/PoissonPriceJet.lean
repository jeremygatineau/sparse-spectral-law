module

public import SparseLaw.Slope.PoissonReadBound

@[expose] public section


/-! # Differentiation in price before integrating a marked list -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Chart Weak
variable {d B q y M : ℝ} {n k : ℕ}

lemma interior_near (a : Inward.interior d B q y) :
    ∀ᶠ x in 𝓝 y, Inward.interior d B q x :=
  (show Continuous (price (d-1)) by unfold price; fun_prop).continuousAt.eventually (lt_mem_nhds a)

lemma speed_next {F : State ℕ → ℝ} (b : 0 < B) (a : Inward.interior d B q y)
    (h : (window ℕ d B q).First n M F) (l : k ≤ n) (x : ℕ → ℝ) :
    HasDerivAt (fun v => iteratedDeriv k (fun u => F (u,x)) v)
      (iteratedDeriv (k+1) (fun u => F (u,x)) y) y := by
  rw [iteratedDeriv_succ]
  apply DifferentiableAt.hasDerivAt
  induction k generalizing F n M with
  | zero =>
    obtain ⟨_,t,_⟩ := h none
    rw [iteratedDeriv_zero]
    exact (speed_deriv b a t x).differentiableAt
  | succ k ih =>
    obtain ⟨g,t,w⟩ := h none
    have r : n = (n-1)+1 := by omega
    rw [r] at w
    have z := w.scale B
    rw [Jet] at z
    rw [iteratedDeriv_succ']
    apply (ih (F := fun v => B*g v) (n := n-1) (M := |B| * M) z.2 (by omega)).congr_of_eventuallyEq
    have e : deriv (fun u => F (u,x)) =ᶠ[𝓝 y] fun u => B*g (u,x) :=
      (interior_near a).mono fun _ j => (speed_deriv b j t x).deriv
    exact e.iteratedDeriv k

lemma log_next (h : 1 < d) (p : 0 < q) (b : 0 < B) (a : Inward.interior d B q y)
    (f : UnitTest n) (l : k < n+2) (r s : ℝ) {z : Sums} (u : 0 ≤ z.1) (v : 0 ≤ z.2) :
    HasDerivAt (fun x => logRead f.k.val k d r s x z) (logRead f.k.val (k+1) d r s y z) y := by
  rcases u.eq_or_lt with e|e
  · simp only [logRead,← e,↓reduceIte]; exact hasDerivAt_const _ _
  have m := mixed_test (B := B) (I := ℕ) h p u v ∅ ∅ (by simpa [pile]) (n+1) r s _ f.unit
  simpa only [pile,Finset.sum_empty,add_zero,logRead,e.ne',↓reduceIte] using!
    speed_next b a m (show k ≤ n+1 by omega) 0

lemma radial_next (h : 1 < d) (b : 0 < B) (a : Inward.interior d B q y)
    (k : ℕ) {z : Sums} (u : 0 ≤ z.1) (v : 0 ≤ z.2) :
    HasDerivAt (fun x => radialRead k d x z) (radialRead (k+1) d y z) y := by
  have m := (radial_jet (I := ℕ) (e := d-1) (B := B) ∅ ∅ (zero_lt_one.trans h) u v
    (k+1)).cut (fun w => q ≤ price (d-1) w.1)
  rw [Jet] at m
  simpa only [pile,Finset.sum_empty,add_zero,radialRead,denom] using!
    speed_next b a m.2 (le_refl k) 0

end SparseLaw.Slope.LogInsert.Inward
