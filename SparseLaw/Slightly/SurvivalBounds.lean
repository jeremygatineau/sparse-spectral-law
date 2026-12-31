module

public import SparseLaw.Agenda.Remarks

@[expose] public section


/-! # The uniform pure-power margin on the surviving tree

The only inputs for the bound are the survival equation, the
degree cap and the interval for w. The coefficient is written after summing
the independent geometric length. The lower-moment terms are separate.
-/
open Filter Topology Set
noncomputable section
namespace SparseLaw.Slightly

/-- Probability of one surviving numerator child and no opposite child,
conditional on survival. -/
def skipProb (d s : ℝ) := d*(1-s)^2

/-- Coefficient of the pure power for an even moment. -/
def purePower (p : ℕ) (d s w : ℝ) :=
  (d-skipProb d s) / ((d*(1-s*w))^p-skipProb d s)

variable {d D s w : ℝ}

/-- Summing the geometric factor with the mean retained count
(d-r)/(1-r) and one factor 1/(dq) at the branching vertex. -/
theorem purePower_sum {p : ℕ} (hr : 0 ≤ skipProb d s) (hr' : skipProb d s < 1)
    (hq : 1 ≤ d*(1-s*w)) :
    HasSum (fun j : ℕ => (d-skipProb d s)/(1-skipProb d s) *
        ((1-skipProb d s)*skipProb d s ^ j) * ((d*(1-s*w))⁻¹^(j+1))^p)
      (purePower p d s w) := by
  set r := skipProb d s
  set a := d*(1-s*w)
  have ha : 0 < a := by linarith
  have hp := one_le_pow₀ hq (n := p)
  have L := (hasSum_geometric_of_lt_one (show 0 ≤ r/a^p by positivity)
    ((div_lt_one (by positivity)).mpr (hr'.trans_le hp))).mul_left ((d-r)/a^p)
  have eq : (d-r)/a^p * (1-r/a^p)⁻¹ = purePower p d s w := by
    change _ = (d-r)/(a^p-r)
    rw [one_sub_div (pow_ne_zero _ ha.ne'), inv_div]
    field_simp
  rw [eq] at L
  refine L.congr_fun fun j => ?_
  have hr1 := sub_pos.mpr hr'
  rw [div_pow, ← pow_mul, mul_comm (j+1) p, pow_mul, inv_pow, pow_succ, inv_pow]
  field_simp

/-- Uniform bound including the explicit interval and margin. -/
theorem purePower_bound (hd : 1 < d) (hD : d ≤ D) (hs : 0 < s)
    (eq : s = 1 - Real.exp (-(d*s))) (hw : w ∈ Icc 0 (1/(8*D)))
    {p : ℕ} (hp : 2 ≤ p) :
    1 + 3*(d-1)/4 ≤ d*(1-s*w) ∧
    purePower p d s w ≤ purePower 2 d s w ∧ purePower 2 d s w ≤ 8*D/(8*D+1) ∧
    8*D/(8*D+1) < 1 := by
  have d0 := zero_lt_one.trans hd
  have D0 := d0.trans_le hD
  have s1 : s < 1 := by linarith [Real.exp_pos (-(d*s))]
  have s2 := (Agenda.root_bounds (ε := d-1) hs (by simpa using eq)).2
  have dw : d*w ≤ 1/8 := by
    have := (le_div_iff₀ (by positivity)).mp hw.2
    linarith [mul_le_mul_of_nonneg_right hD hw.1]
  have a : 1 + 3*(d-1)/4 ≤ d*(1-s*w) := by
    linarith [mul_le_mul_of_nonneg_left dw hs.le]
  have a1 : 1 ≤ d*(1-s*w) := by linarith
  have a2 : (d-1)/2 ≤ (d*(1-s*w))^2-d := by
    nlinarith only [a, sq_nonneg (d*(1-s*w)-1)]
  have b : 0 < d-skipProb d s := by
    unfold skipProb
    nlinarith [mul_pos d0 (by nlinarith : 0 < 1-(1-s)^2)]
  have b' : d-skipProb d s ≤ 4*D*(d-1) := by
    unfold skipProb
    linarith only [mul_nonneg d0.le (sq_nonneg s), mul_le_mul_of_nonneg_left s2 d0.le,
      mul_le_mul_of_nonneg_right hD (sub_pos.mpr hd).le]
  have den : 0 < (d*(1-s*w))^2-skipProb d s := by linarith
  refine ⟨a, div_le_div_of_nonneg_left b.le den
    (sub_le_sub (pow_le_pow_right₀ a1 hp) le_rfl), ?_, (div_lt_one (by positivity)).mpr (by linarith)⟩
  rw [purePower, div_le_div_iff₀ den (by positivity)]
  linarith only [b', mul_le_mul_of_nonneg_left a2 D0.le]

/-- Stability at extinction, hence the length parameter is strictly subcritical. -/
theorem extinction_margin (hd : 1 < d) (hs : 0 < s)
    (eq : s = 1 - Real.exp (-(d*s))) :
    d*(1-s) < 1 ∧ skipProb d s < 1 ∧ d*(1-s)*s/(1-skipProb d s) < 1 := by
  have d0 := zero_lt_one.trans hd
  have s1 : s < 1 := by linarith [Real.exp_pos (-(d*s))]
  have f : (d*s+1)*(1-s) < 1 := by
    have e := Real.add_one_lt_exp (mul_pos d0 hs).ne'
    rw [Real.exp_neg] at eq
    rw [show 1-s = (Real.exp (d*s))⁻¹ by linarith, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact e
  have a : d*(1-s) < 1 := lt_of_mul_lt_mul_right (by linarith only [f] : d*(1-s)*s < 1*s) hs.le
  have b : skipProb d s < 1 := by
    unfold skipProb
    rw [sq, ← mul_assoc]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (by linarith)) a
  refine ⟨a,b,(div_lt_one (sub_pos.mpr b)).mpr ?_⟩
  unfold skipProb
  linarith only [a]

/-- The scale of survival at degree one. -/
theorem survival_ratio {s : ℝ → ℝ}
    (hs : ∀ᶠ d in 𝓝[>] (1:ℝ), 0 < s d ∧ s d = 1 - Real.exp (-(d*s d))) :
    Tendsto (fun d => s d/(d-1)) (𝓝[>] 1) (𝓝 2) := by
  have D : Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1) := nhdsWithin_le_nhds
  have L : Tendsto (fun d : ℝ => 2*(1-2*(d-1))) (𝓝[>] 1) (𝓝 2) := by
    simpa using (((D.sub_const 1).const_mul 2).const_sub 1).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' L tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [hs,self_mem_nhdsWithin] with d h (hd : 1 < d)
    have b := Agenda.root_bounds (ε := d-1) h.1 (by simpa using h.2)
    first | rw [le_div_iff₀ (sub_pos.mpr hd)]; linarith [b.1]
          | rw [div_le_iff₀ (sub_pos.mpr hd)]; linarith [b.2]

/-- The asymptotic probability of stopping at the next vertex. -/
theorem skip_limit {s : ℝ → ℝ}
    (hs : ∀ᶠ d in 𝓝[>] (1:ℝ), 0 < s d ∧ s d = 1 - Real.exp (-(d*s d))) :
    Tendsto (fun d => (1-skipProb d (s d))/(d-1)) (𝓝[>] 1) (𝓝 3) := by
  have D : Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1) := nhdsWithin_le_nhds
  have R := survival_ratio hs
  have L := ((D.mul R).mul (((R.mul (D.sub_const 1))).const_sub 2)).sub_const 1
  norm_num at L
  refine L.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 1 < d)
  have := sub_pos.mpr hd
  unfold skipProb
  field_simp
  ring

/-- Limits of the weights of the (2,0) and (1,1) count pairs and the
single-child multiplier p* of the small-moment argument. -/
theorem branch_weights {s : ℝ → ℝ}
    (hs : ∀ᶠ d in 𝓝[>] (1:ℝ), 0 < s d ∧ s d = 1 - Real.exp (-(d*s d))) :
    Tendsto (fun d => (1-s d)^2*(d*s d)^2/2/(s d*(1-skipProb d (s d)))) (𝓝[>] 1) (𝓝 (1/3)) ∧
    Tendsto (fun d => (1-s d)^2*(d*s d)^2/(s d*(1-skipProb d (s d)))) (𝓝[>] 1) (𝓝 (2/3)) ∧
    Tendsto (fun d => d*(1-s d)*s d/(1-skipProb d (s d))) (𝓝[>] 1) (𝓝 (2/3)) := by
  have D : Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1) := nhdsWithin_le_nhds
  have B := (survival_ratio hs).div (skip_limit hs) (by norm_num)
  have R : Tendsto (fun d => s d/(1-skipProb d (s d))) (𝓝[>] 1) (𝓝 (2/3)) := by
    refine B.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d (hd : 1 < d)
    exact div_div_div_cancel_right₀ (sub_pos.mpr hd).ne' _ _
  have S : Tendsto s (𝓝[>] 1) (𝓝 0) := by
    have L := (survival_ratio hs).mul (D.sub_const 1)
    norm_num at L
    refine L.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d (hd : 1 < d)
    exact div_mul_cancel₀ _ (sub_pos.mpr hd).ne'
  have A := (S.const_sub 1).mul D
  have P := (A.pow 2).mul R
  have Q := A.mul R
  have T := P.div_const 2
  norm_num at P Q T
  refine ⟨T.congr' ?_, P.congr' ?_, Q.congr' ?_⟩
  all_goals
    filter_upwards [hs] with d hd
    have h := hd.1
    field_simp

/-- Tail at y ≥ 0 of the scaled number of skipped vertices. The exponent
is the first integer strictly larger than y/(d-1). -/
theorem length_tail {s : ℝ → ℝ}
    (hs : ∀ᶠ d in 𝓝[>] (1:ℝ), 0 < s d ∧ s d = 1 - Real.exp (-(d*s d)))
    {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun d => skipProb d (s d) ^ (⌊y/(d-1)⌋₊+1)) (𝓝[>] (1:ℝ)) (𝓝 (Real.exp (-3*y))) := by
  let r := fun d => skipProb d (s d)
  let N := fun d : ℝ => ⌊y/(d-1)⌋₊+1
  have D : Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1) := nhdsWithin_le_nhds
  have R : Tendsto r (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have L := ((skip_limit hs).mul (D.sub_const 1)).const_sub 1
      norm_num at L
      refine L.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with d (hd : 1 < d)
      simp only [r, div_mul_cancel₀ _ (sub_pos.mpr hd).ne', sub_sub_cancel]
    · filter_upwards [hs,self_mem_nhdsWithin] with d h (hd : 1 < d)
      exact (extinction_margin hd h.1 h.2).2.1.ne
  have L : Tendsto (fun d => Real.log (r d)/(d-1)) (𝓝[>] 1) (𝓝 (-3)) := by
    have log := (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_log (one_ne_zero : (1:ℝ) ≠ 0))).comp R
    have T := log.mul (skip_limit hs).neg
    simp only [inv_one, one_mul] at T
    refine T.congr' ?_
    filter_upwards [R.eventually self_mem_nhdsWithin] with d h
    have e : r d - 1 ≠ 0 := sub_ne_zero.mpr h
    change slope Real.log 1 (r d) * -((1-r d)/(d-1)) = _
    rw [slope_def_field, Real.log_one, sub_zero, ← neg_div, neg_sub, div_mul_div_cancel₀ e]
  have A : Tendsto (fun d => (N d:ℝ)*(d-1)) (𝓝[>] 1) (𝓝 y) := by
    have up : Tendsto (fun d : ℝ => y+(d-1)) (𝓝[>] 1) (𝓝 y) := by simpa using (D.sub_const 1).const_add y
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with d (hd : 1 < d)
      simpa [N] using ((div_lt_iff₀ (sub_pos.mpr hd)).mp (Nat.lt_floor_add_one (y/(d-1)))).le
    · filter_upwards [self_mem_nhdsWithin] with d (hd : 1 < d)
      have b := (le_div_iff₀ (sub_pos.mpr hd)).mp (Nat.floor_le (div_nonneg hy (sub_pos.mpr hd).le))
      simp only [N,Nat.cast_add,Nat.cast_one]
      linarith
  refine (L.mul A).rexp.congr' ?_
  filter_upwards [hs,self_mem_nhdsWithin] with d h (hd : 1 < d)
  have s1 : 0 < 1-s d := by linarith [h.2, Real.exp_pos (-(d*s d))]
  have r0 : 0 < r d := mul_pos (one_pos.trans hd) (pow_pos s1 _)
  have e := sub_pos.mpr hd
  change Real.exp (Real.log (r d)/(d-1)*((N d:ℝ)*(d-1))) = (r d)^(N d)
  rw [show Real.log (r d)/(d-1)*((N d:ℝ)*(d-1)) = N d * Real.log (r d) by field_simp,
    Real.exp_nat_mul, Real.exp_log r0]

end SparseLaw.Slightly
