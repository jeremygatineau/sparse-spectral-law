module

public import SparseLaw.Slope.CriticalMoments

@[expose] public section


/-! # A single pair of bounds near the critical face

If no neighbourhood works, take a failing point at distance less
than 1/(n+1) with proposed bound n+1. A convergent subsequence of
the window coordinates contradicts the path estimate.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Stationary LogInsert

lemma twoPowers.mono {z : RealLaw} {r K B : ℝ} (h : twoPowers z r K) (e : K ≤ B) :
    twoPowers z r B := ⟨⟨h.1.1,h.1.2.trans e⟩,⟨h.2.1,h.2.2.trans e⟩⟩

theorem critical_uniform {S : Set ℝ} (C : IsCompact S) (h : S ⊆ Ioi (0:ℝ))
    {r : ℝ} (p : r ∈ Ioc (0:ℝ) 1) (a : ∀ x ∈ S, r*|x-1| < 1) :
    ∃ δ > (0:ℝ), ∃ K > (0:ℝ), ∀ d : ℝ≥0, ∀ hd : 1 < (d:ℝ), ∀ q : Price,
      (d:ℝ)-1 < δ → (1-(q:ℝ))/((d:ℝ)-1) ∈ S → twoPowers (liveLaw hd q) r K := by
  by_contra! bad
  choose D H q U V W using fun n : ℕ =>
    bad (1/((n:ℝ)+1)) (by positivity) ((n:ℝ)+1) (by positivity)
  obtain ⟨x,hx,φ,m,L⟩ := C.tendsto_subseq V
  have A : Tendsto (fun n => (D n:ℝ)-1) atTop (𝓝 0) :=
    squeeze_zero (fun n => (sub_pos.mpr (H n)).le) (fun n => (U n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have E : Tendsto (fun n => (D n:ℝ)) atTop (𝓝 1) := by simpa using A.add_const 1
  let P : Critical x := ⟨D ∘ φ,q ∘ φ,fun n => H (φ n),E.comp m.tendsto_atTop,h hx,L⟩
  obtain ⟨K,_,T⟩ := P.moments p (a x hx)
  obtain ⟨n,j,u⟩ := (T.and ((tendsto_natCast_atTop_atTop.comp m.tendsto_atTop).eventually
    (eventually_ge_atTop K))).exists
  exact W (φ n) (twoPowers.mono j (le_trans u (le_add_of_nonneg_right zero_le_one)))

theorem critical_near {x r : ℝ} (hx : 0 < x) (p : r ∈ Ioc (0:ℝ) 1)
    (a : r*|x-1| < 1) :
    ∃ δ > (0:ℝ), ∃ K > (0:ℝ), ∀ d : ℝ≥0, ∀ hd : 1 < (d:ℝ), ∀ q : Price,
      (d:ℝ)-1 < δ → |(1-(q:ℝ))/((d:ℝ)-1)-x| < δ → twoPowers (liveLaw hd q) r K := by
  have J : ContinuousAt (fun y : ℝ => r*|y-1|) x := by fun_prop
  obtain ⟨e,h,u⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((lt_mem_nhds hx).and (J.eventually (gt_mem_nhds a)))
  obtain ⟨δ,b,K,k,H⟩ := critical_uniform (isCompact_closedBall x e) (fun _ w => (u w).1)
    p (fun _ w => (u w).2)
  refine ⟨min δ e,lt_min b h,K,k,fun d hd q j w => H d hd q (lt_of_lt_of_le j (min_le_left _ _)) ?_⟩
  rw [Metric.mem_closedBall,Real.dist_eq]
  exact w.le.trans (min_le_right ..)

end SparseLaw.Slope.Survival
