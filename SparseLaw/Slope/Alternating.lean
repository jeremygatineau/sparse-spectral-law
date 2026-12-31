module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section


/-! # Propagation of extrema in the signed log response

Equality in the comparison propagates an extremum of k/H, reversing
its sign on the opposite branch. The same branch can be used repeatedly.
The second iterate contracts on the closed half-line, and its fixed point
is strictly positive. Thus the argument requires no value of k/H at zero.
-/
open Filter Topology Set
open scoped NNReal
noncomputable section
namespace SparseLaw.Slope

def opposite (C a d t : ℝ) := C / (a + t/d)

variable {C a d : ℝ} (hC : 0 < C) (ha : 0 < a) (hd : 0 < d)
include hC ha hd

private lemma opposite_pos {t : ℝ} (ht : 0 ≤ t) : 0 < opposite C a d t := by
  unfold opposite
  positivity

private lemma twice :
    ∃ r : ℝ≥0, r < 1 ∧ LipschitzOnWith r ((opposite C a d) ∘ (opposite C a d)) (Ici 0) := by
  let f := opposite C a d
  let K := fun t : ℝ => ((C/d)/(a*(a+t/d)+C/d))^2
  have der (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f (-(C/d)/(a+t/d)^2) t := by
    have h := (hasDerivAt_const t C).div (((hasDerivAt_id' t).div_const d).const_add a)
      (by positivity : a+t/d ≠ 0)
    exact h.congr_deriv (by ring)
  have comp (t : ℝ) (ht : t ∈ Ici 0) : HasDerivWithinAt (f ∘ f) (K t) (Ici 0) t := by
    have ht' : 0 ≤ t := ht
    apply HasDerivAt.hasDerivWithinAt
    refine ((der (f t) (opposite_pos hC ha hd ht').le).comp t (der t ht')).congr_deriv ?_
    unfold K f opposite
    field_simp
  have small : K 0 < 1 := by
    unfold K
    apply pow_lt_one₀ (by positivity) _ (by decide)
    rw [div_lt_one (by positivity)]
    simp only [zero_div, add_zero]
    linarith [mul_pos ha ha]
  refine ⟨⟨K 0, sq_nonneg _⟩, small,
    (convex_Ici (0:ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le comp ?_⟩
  intro t ht
  change ‖K t‖ ≤ K 0
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have ht' : 0 ≤ t := ht
  unfold K
  gcongr

/-- Even iterates from every nonnegative input tend to the same strictly
positive fixed point of the one-step map. -/
theorem opposite_limit :
    ∃ z > 0, opposite C a d z = z ∧ ∀ t ≥ 0,
      Tendsto (fun n : ℕ => ((opposite C a d) ∘ (opposite C a d))^[n] t) atTop (𝓝 z) := by
  let f := opposite C a d
  let g := f ∘ f
  have pos {t : ℝ} (ht : 0 ≤ t) : 0 < f t := opposite_pos hC ha hd ht
  have maps : MapsTo g (Ici 0) (Ici 0) := fun _ ht => (pos (pos ht).le).le
  obtain ⟨r,hr,hg⟩ := twice hC ha hd
  have H : ContractingWith r (maps.restrict g (Ici 0) (Ici 0)) := ⟨hr, fun x y => hg x.property y.property⟩
  have limit (t : ℝ) (ht : 0 ≤ t) := ContractingWith.exists_fixedPoint'
    isClosed_Ici.isComplete maps H (show t ∈ Ici 0 from ht) (edist_ne_top _ _)
  obtain ⟨z,hz,fz,-⟩ := limit 0 le_rfl
  have unique {y : ℝ} (hy : y ∈ Ici 0) (fy : g y = y) : y = z := by
    have A : Function.IsFixedPt (maps.restrict g (Ici 0) (Ici 0)) ⟨y,hy⟩ := Subtype.ext fy
    have B : Function.IsFixedPt (maps.restrict g (Ici 0) (Ici 0)) ⟨z,hz⟩ := Subtype.ext fz
    exact congrArg Subtype.val (H.fixedPoint_unique' A B)
  have fix : f z = z := unique (pos hz).le (congrArg f fz)
  refine ⟨z, (pos hz).trans_eq fix, fix, fun t ht => ?_⟩
  obtain ⟨y,hy,fy,L,-⟩ := limit t ht
  rwa [unique hy fy] at L

/-- The maximum principle for the signed equation after equality has
propagated to the opposite branch. R is the ratio on the mark scale. -/
theorem alternating_zero {R : ℝ → ℝ} (hR : ContinuousOn R (Ioi 0))
    {M t : ℝ} (ht : 0 < t) (hm : R t = M)
    (step : ∀ u > 0, |R u| = |M| → R (opposite C a d u) = -R u) : M = 0 := by
  let f := opposite C a d
  obtain ⟨z,hz,hf,L⟩ := opposite_limit hC ha hd
  have E (n : ℕ) : 0 < (f ∘ f)^[n] t ∧ R ((f ∘ f)^[n] t) = M := by
    induction n with
    | zero => exact ⟨ht,hm⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.comp_apply]
      have p := opposite_pos hC ha hd ih.1.le
      have s := step _ ih.1 (congrArg abs ih.2)
      refine ⟨opposite_pos hC ha hd p.le, ?_⟩
      rw [step _ p (by rw [s, abs_neg, ih.2]), s, ih.2, neg_neg]
  have l := (hR.continuousAt (Ioi_mem_nhds hz)).tendsto.comp (L t ht.le)
  have e : R z = M := tendsto_nhds_unique l (tendsto_const_nhds.congr fun n => (E n).2.symm)
  have s := step z hz (congrArg abs e)
  rw [hf,e] at s
  linarith

/-- The positive equation propagates either extremal value unchanged.
Thus two such extrema have the same value at the common limit. -/
theorem propagated_equal {R : ℝ → ℝ} (hR : ContinuousOn R (Ioi 0))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (step : ∀ u > 0, R u = R s ∨ R u = R t → R (opposite C a d u) = R u) :
    R s = R t := by
  let f := opposite C a d
  obtain ⟨z,hz,-,L⟩ := opposite_limit hC ha hd
  have atLimit (v : ℝ) (hv : 0 < v) (e : R v = R s ∨ R v = R t) : R z = R v := by
    have E (n : ℕ) : 0 < (f ∘ f)^[n] v ∧ R ((f ∘ f)^[n] v) = R v := by
      induction n with
      | zero => exact ⟨hv,rfl⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.comp_apply]
        have p := opposite_pos hC ha hd ih.1.le
        have a := step _ ih.1 (by rw [ih.2]; exact e)
        refine ⟨opposite_pos hC ha hd p.le, ?_⟩
        rw [step _ p (by rw [a,ih.2]; exact e), a, ih.2]
    exact tendsto_nhds_unique ((hR.continuousAt (Ioi_mem_nhds hz)).tendsto.comp (L v hv.le))
      (tendsto_const_nhds.congr fun n => (E n).2.symm)
  exact (atLimit s hs (.inl rfl)).symm.trans (atLimit t ht (.inr rfl))

end SparseLaw.Slope
