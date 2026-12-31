module

public import SparseLaw.MessageLaw.Stability

@[expose] public section


/-! # Uniform stability from an admissible neighborhood -/

noncomputable section
namespace SparseLaw.MessageLaw
open MeasureTheory Stationary.Tree
open scoped NNReal

private lemma combine_errors {A T M K e z b x y u : ℝ} {n : ℕ}
    (hA : 0 < A) (hT : 0 < T) (hM : 1 ≤ M)
    (hK : A*(1+M) + T*(A*(1+M)+1) + M ≤ K)
    (he : 0 ≤ e) (hb : b ≤ M/n) (hu : |y-u| ≤ M/n)
    (hz : z ≤ A*(e+b+1/n)) (hx : |x-y| ≤ T*(z+1/n)) :
    z + |x-u| ≤ K*(e+1/n) := by
  have hm : 0 ≤ M := zero_le_one.trans hM
  have hn : (0:ℝ) ≤ 1/n := by positivity
  have small : M/n ≤ M*(e+1/n) := by
    rw [mul_add, ← mul_div_assoc, mul_one]
    exact le_add_of_nonneg_left (mul_nonneg hm he)
  have hz' : z ≤ A*(1+M)*(e+1/n) := by
    rw [mul_assoc A, add_mul, one_mul]
    exact hz.trans (mul_le_mul_of_nonneg_left (by linarith only [hb, small]) hA.le)
  have hx' : |x-y| ≤ T*(A*(1+M)+1)*(e+1/n) := by
    rw [mul_assoc T, add_mul, one_mul]
    exact hx.trans (mul_le_mul_of_nonneg_left (add_le_add hz' (le_add_of_nonneg_left he)) hT.le)
  apply le_trans _ (mul_le_mul_of_nonneg_right hK (add_nonneg he hn))
  rw [add_mul, add_mul, add_assoc]
  exact add_le_add hz' ((abs_sub_le x y u).trans (add_le_add hx' (hu.trans small)))

theorem Control.conclude {D : Bounds} {H m δ M : ℝ} (C : Control D H m)
    (a : C.Admissible δ) (hM : 1 ≤ M) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {n k : ℕ} {L : ListParams n} {d : ℝ≥0} {q v B r : ℝ}
      {P : FiniteLaw} (R : Center D q L P δ), L.d = (d:ℝ) → L.v = v →
      (∀ X, CloseTo k B r L P X → Near D H m L P δ X) →
      |P.E id - Stationary.mean d q v| ≤ 1/n →
      (∫ w, stationary d q v w ^ 2 ∂poisson d) ≤ M →
      disc (update q (D.lp.trans_le R.low) (base L P) (base L P)) P ≤ M/n →
      |radial q (base L P) (base L P) - Stationary.regularized d q v| ≤ M/n →
      ∃ w : ℝ → ℝ, Stable d q v k B r K C.ρ L P w := by
  obtain ⟨A,hA,inv⟩ := C.inverse_of_admissible a
  obtain ⟨T,hT,change⟩ := radial_change D
  let K := max (max M (C.lo⁻¹*C.hi)) (A*(1+M) + T*(A*(1+M)+1) + M)
  have mk : M ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have wk : C.lo⁻¹*C.hi ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨K,hM.trans mk,?_⟩
  intro n k L d q v B r P R hd hv near approx second residual radialErr
  have hl := C.lopos
  have hi := (inv_pos.mpr hl).le
  refine ⟨fun x => C.lo⁻¹*C.w P x,D.lp.trans_le R.low,hd,hv,?_,?_,approx,
    second.trans mk,?_,?_⟩
  · intro t ht
    have env := C.envelope R.mark
    exact ⟨(inv_mul_cancel₀ hl.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (env.lower t ht).2 hi),
      (mul_le_mul_of_nonneg_left (env.upper t ht).2 hi).trans wk⟩
  · intro x y hx hy
    rw [← mul_sub, abs_mul, abs_of_nonneg hi]
    apply (mul_le_mul_of_nonneg_left (C.lip R.mark x y hx hy) hi).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right wk (abs_nonneg _)
  · intro X Y hx hy t ht
    have one : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
    have f := C.fourth_near a R (near X hx) (near Y hy) 1 1 one one t ht
    rw [K₂_scale, R.degree, mul_left_comm C.ρ]
    apply mul_le_mul_of_nonneg_left _ hi
    simpa only [Marks.mix, Marks.input, ListParams.blend_one] using f
  · intro X Y hx hy mean
    exact combine_errors hA hT hM (le_max_right _ _)
      (add_nonneg (disc_nonneg _ _) (disc_nonneg _ _)) residual radialErr
      (inv R (near X hx) (near Y hy) mean) (change R (near X hx) (near Y hy))

end SparseLaw.MessageLaw
