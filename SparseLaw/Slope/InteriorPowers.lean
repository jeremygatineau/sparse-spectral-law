module

public import SparseLaw.Slope.CriticalUniform

@[expose] public section


/-! # Local two-sided powers above degree one

On a path with limiting degree strictly above one the mass at zero
already gives a strict margin. The closed-set inequality at the
limiting input law and continuity of the two multipliers preserve it.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Stationary LogInsert LogInsert.Power

private lemma robust_margin (b : Base) :
    ∃ c > (0:ℝ), ∃ r ∈ Ioc (0:ℝ) 1, ∃ U > b.inputs.real (Iic c),
      ∃ δ > (0:ℝ), U*b.multiplier b.q r < 1-δ ∧ U*b.multiplier b.q (-r) < 1-δ := by
  obtain ⟨c,h,r,p,H,J⟩ := b.threshold
  let m := b.inputs.real (Iic c)
  have e : b.inputs.real (Icc 0 c) = m := by
    unfold m
    rw [measureReal_def,measureReal_def]
    exact congrArg ENNReal.toReal (measure_congr
      (b.sum_nn.mono fun _ i => ⟨fun k => k.2,fun k => ⟨i,k⟩⟩))
  rw [e] at H J
  have u : Tendsto (fun x => x*b.multiplier b.q r) (𝓝[>] m)
      (𝓝 (m*b.multiplier b.q r)) := (continuous_id.mul continuous_const).continuousWithinAt
  have v : Tendsto (fun x => x*b.multiplier b.q (-r)) (𝓝[>] m)
      (𝓝 (m*b.multiplier b.q (-r))) := (continuous_id.mul continuous_const).continuousWithinAt
  obtain ⟨U,j,k,l⟩ := ((show ∀ᶠ x in 𝓝[>] m, m < x from self_mem_nhdsWithin).and
    ((u.eventually (gt_mem_nhds H)).and (v.eventually (gt_mem_nhds J)))).exists
  obtain ⟨δ,a,z⟩ := exists_between (sub_pos.mpr (max_lt k l))
  exact ⟨c,h,r,p,U,j,δ,a,by linarith [le_max_left (U*b.multiplier b.q r) (U*b.multiplier b.q (-r))],
    by linarith [le_max_right (U*b.multiplier b.q r) (U*b.multiplier b.q (-r))]⟩

theorem interior_powers {d : ℝ≥0} {D : ℕ → ℝ≥0} (hd : 1 < (d:ℝ)) (hD : ∀ n, 1 < (D n:ℝ))
    (L : Tendsto (fun n => (D n:ℝ)) atTop (𝓝 d))
    (x : Price) {y : ℕ → Price} (P : Tendsto (fun n => (y n:ℝ)) atTop (𝓝 (x:ℝ))) :
    ∃ r ∈ Ioc (0:ℝ) 1, ∃ K > (0:ℝ), ∀ᶠ n in atTop, twoPowers (liveLaw (hD n) (y n)) r K := by
  let b := base hd x
  let B := fun n => base (hD n) (y n)
  obtain ⟨c,h,r,p,U,u,δ,k,A,C⟩ := robust_margin b
  have m : b.inputs (Iic c) < ENNReal.ofReal U :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr u
  have I := input_limit (a := law hd x) (m := fun n => law (hD n) (y n)) (η := 0)
    (v := fun _ => 0) (zero_lt_one.trans hd) L tendsto_const_nhds (moving_law hd hD L x P)
  have M := eventually_lt_of_limsup_lt ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    I (isClosed_Iic (a := c))).trans_lt m)
  have R (a : ℝ) (l : U*b.multiplier b.q a < 1-δ) :
      ∀ᶠ n in atTop, (B n).inputs.real (Iic c)*(B n).multiplier (B n).q a ≤ 1-δ*(1-chi (D n)) := by
    let f := fun w : ℝ × ℝ => U*(w.1*gain w.1 w.2 a)
    have V : ContinuousAt f ((d:ℝ),(x:ℝ)) := by
      have i := zero_lt_one.trans hd
      have j := x.2.1
      unfold f gain
      fun_prop (disch := first | exact Or.inl (by positivity) | positivity)
    have T := V.tendsto.comp (L.prodMk_nhds P)
    have l' : f ((d:ℝ),(x:ℝ)) < 1-δ := l
    filter_upwards [M,T.eventually (gt_mem_nhds l')] with n w j
    have t : (B n).inputs.real (Iic c) ≤ U := ENNReal.toReal_le_of_le_ofReal
      (measureReal_nonneg.trans u.le) w.le
    change U*(B n).multiplier (B n).q a < 1-δ at j
    exact (mul_le_mul_of_nonneg_right t (B n).multi_nn).trans
      (j.le.trans (sub_le_sub_left (mul_le_of_le_one_right k.le (live_spec (hD n) (y n)).le) _))
  refine ⟨r,p,liveConstant c r δ (d+1:ℝ),constant_pos h k,?_⟩
  filter_upwards [R r A,R (-r) C,L.eventually (gt_mem_nhds (lt_add_one (d:ℝ)))] with n l j u
  exact bounds_of_gap (B n) (live_spec (hD n) (y n)) h p k u.le (y n).2.2.le l j

end SparseLaw.Slope.Survival
