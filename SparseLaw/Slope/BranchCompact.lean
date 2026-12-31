module

public import SparseLaw.Slope.BranchEstimates

@[expose] public section


/-! # Compactness in value at a single reference operator

The bounded C¹ ball is compact only locally and only in value. Apply
the drift at the base to recover a global estimate there. This way
the varying operators need only be close on the values of this ball.
-/
open MeasureTheory Set Filter Topology Real
open scoped BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Branch
variable {Ω : Type} [MeasurableSpace Ω] (P : Branch Ω)

structure Drift where
  W : Test
  I : Set ℝ
  δ : ℝ
  compact : IsCompact I
  ne : I.Nonempty
  pos : 0 < δ
  lo : ∀ u, 1 ≤ W u
  loss : ∀ u ∉ I, P.K W u ≤ W u - δ

def Trivial : Prop :=
  ∀ γ ∈ Icc (0:ℝ) 1, ∀ k : Test, (∀ u, k u = γ * P.L k u) → k = 0

lemma limit_zero (h : P.Trivial) {γ : ℕ → ℝ} {g : ℝ} {f : ℕ → C1} {k : Test}
    (hg : g ∈ Icc (0:ℝ) 1) (G : Tendsto γ atTop (𝓝 g))
    (unit : ∀ n, ‖f n‖ ≤ 1)
    (L : Tendsto (fun n => ‖(P.system (γ n) (f n)).val‖) atTop (𝓝 0))
    (U : ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun n => (f n).val) k atTop K) :
    k = 0 := by
  have c (u : ℝ) : Tendsto (fun n => (f n).val u) atTop (𝓝 (k u)) :=
    (U {u} isCompact_singleton).tendsto_at (mem_singleton u)
  apply h _ hg
  intro u
  have a : Tendsto (fun n => P.L (f n).val u) atTop (𝓝 (P.L k u)) := by
    unfold Branch.L
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (P.mt _ _).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · exact fun n => (P.bound (f n).val u).mono fun _ e =>
        e.trans ((f n).val_le.trans (unit n))
    · exact .of_forall fun z => (c _).const_mul (P.c u z)
  have v : Tendsto (fun n => (P.system (γ n) (f n)).val u) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (P.system (γ n) (f n)).val.norm_coe_le_norm _) L
  simp only [system_val] at v
  exact sub_eq_zero.mp (tendsto_nhds_unique ((c _).sub (G.mul a)) v)

theorem modulus (D : P.Drift) (h : P.Trivial) {ε : ℝ} (e : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ γ ∈ Icc (0:ℝ) 1, ∀ f : C1,
      ‖f‖ ≤ 1 → ‖(P.system γ f).val‖ ≤ δ → ‖f.val‖ < ε := by
  by_contra! bad
  choose γ hg f hf using fun n : ℕ => bad (1/((n:ℝ)+1)) (by positivity)
  have a : Tendsto (fun n => ‖(P.system (γ n) (f n)).val‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun n => (hf n).2.1) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨g,hg',φ,hφ,G⟩ := isCompact_Icc.tendsto_subseq hg
  obtain ⟨k,ψ,hψ,_,U⟩ := C1.subseq (f := f ∘ φ) (fun n => (hf _).1)
  let r := φ ∘ ψ
  have R : Tendsto r atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have z := P.limit_zero h (f := f ∘ r) (γ := γ ∘ r) hg' (G.comp hψ.tendsto_atTop)
    (fun _ => (hf _).1) (a.comp R) U
  subst k
  have b : Tendsto (fun t : ℝ => (t+t)/min D.δ 1 * ‖D.W‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun t : ℝ => (t+t)/min D.δ 1 * ‖D.W‖) 0 by
      fun_prop).continuousWithinAt (s := Ioi 0) |>.tendsto
  obtain ⟨δ,(p : 0 < δ),small⟩ := (eventually_mem_nhdsWithin.and
    (b.eventually (gt_mem_nhds e))).exists
  obtain ⟨n,local',err⟩ := ((Metric.tendstoUniformlyOn_iff.mp (U D.I D.compact) δ p).and
    ((a.comp R).eventually (gt_mem_nhds p))).exists
  have l := P.values D.pos D.lo D.loss (hg (r n)) (f (r n)) p.le (fun u hu => by
    simpa [Real.dist_eq,r] using (local' u hu).le)
  apply (hf (r n)).2.2.not_gt
  refine l.trans_lt (lt_of_le_of_lt ?_ small)
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (add_le_add err.le le_rfl) (lt_min D.pos one_pos).le)
    (norm_nonneg _)

end SparseLaw.Slope.LogInsert.Branch
