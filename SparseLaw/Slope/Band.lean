module

public import SparseLaw.Slope.Regular
public import SparseLaw.Slope.Prepare
public import SparseLaw.Slope.Deriv
public import SparseLaw.Slope.StarsMean

@[expose] public section


/-! # Positive radial derivative and an approximation at positive width

Only the pointwise limit of the regularized radial law is used here.
All regularity and nondegeneracy constants are local to the price band. -/
noncomputable section
namespace SparseLaw.Slope
open Set Filter Topology
open scoped NNReal

variable {d : ℝ≥0} {l u : ℝ} {F : ℝ → ℝ}

/-- Work on the closed interval including its two endpoints. -/
structure Band (d : ℝ≥0) (l u : ℝ) (F : ℝ → ℝ) where
  a : ℝ
  v₀ : ℝ
  c : ℝ
  C : ℝ
  α : ℝ
  ap : 0 < a
  vp : 0 < v₀
  cp : 0 < c
  Cp : 0 < C
  αp : 0 < α
  derivAt : ∀ q ∈ Icc l u, HasDerivAt F (deriv F q) q
  lower : ∀ q ∈ Icc l u, a ≤ deriv F q
  cont : ContinuousOn (deriv F) (Icc l u)
  holder : ∀ {q t δ : ℝ}, q ∈ Icc l u → t ∈ Icc l u →
    0 < δ → δ ≤ 1 → |t-q| ≤ c*δ → |deriv F t - deriv F q| ≤ C*δ^α
  approx : ∀ {q t δ v : ℝ}, q ∈ Icc l u → t ∈ Icc l u → t ≠ q →
    0 < δ → δ ≤ 1 → v ∈ Ioc 0 v₀ → |t-q| ≤ c*δ → v ≤ c*δ →
    |radialSec d q t v - deriv F q| ≤ C*δ^α

private lemma lower_deriv {a q : ℝ}
    (low : ∀ {q t : ℝ}, q ∈ Icc l u → t ∈ Icc l u → t < q → a*(q-t) ≤ F q - F t)
    (hq : q ∈ Ioo l u) (df : HasDerivAt F (deriv F q) q) : a ≤ deriv F q := by
  apply ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp df).mono_left (nhdsGT_le_nhdsNE q))
  filter_upwards [Ioc_mem_nhdsGT hq.2] with x hx
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hx.1)]
  exact low ⟨hq.1.le.trans hx.1.le,hx.2⟩ (Ioo_subset_Icc_self hq) hx.1

/-- On every compact subinterval of the outer band the limiting derivative is
Hölder, uniformly positive, and recovered by positive-width secants. -/
theorem band (hd : 1 < (d:ℝ)) (hl : 1/(d:ℝ)<l) (hlu : l ≤ u) (hu : u < 1)
    (lim : ∀ q, 0 < q → Tendsto (Stationary.regularized d q) (𝓝[>] 0) (𝓝 (F q))) :
    Nonempty (Band d l u F) := by
  obtain ⟨i,hi,il⟩ := exists_between hl
  obtain ⟨j,uj,hj⟩ := exists_between hu
  have ij := (il.le.trans hlu).trans uj.le
  have ip := (one_div_pos.mpr (zero_lt_one.trans hd)).trans hi
  have L (p : ℝ) (hp : p ∈ Icc i j) := lim p (ip.trans_le hp.1)
  have sub : Icc l u ⊆ Ioo i j := Icc_subset_Ioo il uj
  obtain ⟨B⟩ := prepare_box hd hi ij hj
  obtain ⟨c,C,α,pc,pC,pa,h⟩ := B.regular
  obtain ⟨a,ap,low⟩ := Stars.lower hd ip ij hj L
  have df (q : ℝ) (hq : q ∈ Icc l u) := h.hasDerivAt B.vp pc pC pa L (sub hq)
  refine ⟨a,B.v₀,c,2*C,α,ap,B.vp,pc,by positivity,pa,df,
    fun q hq => lower_deriv low (sub hq) (df q hq),
    (h.continuousOn B.vp pc pC pa L).mono sub,?_,?_⟩
  · exact fun {_ _ _} hq ht hδ h₁ hs =>
      h.holder B.vp pc pC pa L (sub hq) hδ h₁ (sub ht) hs
  · intro q t δ v hq ht ne hδ h₁ hv hs hw
    exact (h.approx B.vp pc pC pa L (sub hq) hδ h₁ (Ioo_subset_Icc_self (sub ht))
      ne hv hs hw).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Ordinary Hölder estimate on the entire compact interval. -/
theorem Band.holder_standard (B : Band d l u F) :
    ∃ M : ℝ, 0 < M ∧ ∀ q ∈ Icc l u, ∀ t ∈ Icc l u,
      |deriv F t - deriv F q| ≤ M*|t-q|^B.α := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn B.cont
  have cp := B.cp
  have ap := B.αp
  have p := B.Cp
  let N := B.C + 2*|K|
  have pn : 0 < N := add_pos_of_pos_of_nonneg p (by positivity)
  refine ⟨N/B.c^B.α,by positivity,?_⟩
  intro q hq t ht
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  by_cases ne : t = q
  · rw [ne,sub_self,abs_zero,zero_mul]; positivity
  rcases le_total |t-q| B.c with a | a
  · have be := B.holder hq ht (div_pos (abs_pos.mpr (sub_ne_zero.mpr ne)) cp)
      ((div_le_one cp).mpr a) (mul_div_cancel₀ _ cp.ne').symm.le
    rw [Real.div_rpow (abs_nonneg _) cp.le, ← mul_div_assoc, le_div_iff₀ (by positivity)] at be
    exact be.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by positivity))
  · have b (x : ℝ) (hx : x ∈ Icc l u) : |deriv F x| ≤ |K| := by
      simpa only [Real.norm_eq_abs] using (hK x hx).trans (le_abs_self K)
    exact mul_le_mul ((abs_sub _ _).trans ((add_le_add (b _ ht) (b _ hq)).trans
      (by unfold N; linarith))) (Real.rpow_le_rpow cp.le a ap.le) (by positivity) pn.le

end SparseLaw.Slope
