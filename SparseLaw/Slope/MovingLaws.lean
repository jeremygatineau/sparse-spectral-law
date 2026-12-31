module

public import SparseLaw.Slope.ExtinctionTests

@[expose] public section


/-! # Moving degrees above one with the original survival labels

The limits are for the entire sequence. At zero width take limits of
vertical sequences inside a smaller closed neighbourhood. For log laws
first subtract the moving atom and divide by the live probability.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Stationary Stationary.Tree LogInsert Moving

variable {d : ℝ≥0} {D : ℕ → ℝ≥0} (hd : 1 < (d:ℝ)) (hD : ∀ n, 1 < (D n:ℝ))
    (L : Tendsto (fun n => (D n:ℝ)) atTop (𝓝 d)) (x : Price)

include L in
theorem moving_law {y : ℕ → Price} (P : Tendsto (fun n => (y n:ℝ)) atTop (𝓝 (x:ℝ))) :
    Tendsto (fun n => pm (law (hD n) (y n))) atTop (𝓝 (pm (law hd x))) := by
  intro W w
  obtain ⟨U,u,c,i⟩ := exists_mem_nhds_isClosed_subset w
  have H := (joint_limit hd x).eventually u
  rw [eventually_nhdsWithin_iff] at H
  have B : Tendsto (fun n => ((D n:ℝ),(y n:ℝ),(0:ℝ))) atTop (𝓝 (atBase (base hd x))) :=
    L.prodMk_nhds (P.prodMk_nhds tendsto_const_nhds)
  change ∀ᶠ n in atTop, pm (law (hD n) (y n)) ∈ W
  filter_upwards [B.eventually H.eventually_nhds] with n h
  refine i (c.mem_of_tendsto (vertical (hD n) (y n)) ?_)
  have V : Tendsto (fun k : ℕ => ((D n:ℝ),(y n:ℝ),1/((k:ℝ)+1))) atTop
      (𝓝 ((D n:ℝ),(y n:ℝ),0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat)
  filter_upwards [V.eventually h] with k hk
  exact hk ⟨hD n,(y n).2.1,show 0 < 1/((k:ℝ)+1) by positivity⟩

include L in
theorem moving_logs {y : ℕ → Price} (P : Tendsto (fun n => (y n:ℝ)) atTop (𝓝 (x:ℝ))) :
    Tendsto (fun n => logLaw (liveLaw (hD n) (y n))) atTop (𝓝 (logLaw (liveLaw hd x))) := by
  exact log_limit (live_spec hd x).active
    (varying_live_limit (live_spec hd x) (fun n => live_spec (hD n) (y n))
      ((chi_limit hd hD L).const_sub 1) (moving_law hd hD L x P))

include hD L in
theorem moving_labels {p v : ℕ → ℝ} (hp : ∀ n, 0 < p n)
    (P : Tendsto p atTop (𝓝 (x:ℝ))) (hv : ∀ n, 0 < v n) (V : Tendsto v atTop (𝓝 0))
    (f g : ℝ →ᵇ ℝ) :
    Tendsto (fun n => (∫ w in extinct (D n), g (stationary (D n) (p n) (v n) w) ∂poisson (D n)) +
       ∫ w in (extinct (D n))ᶜ, f (stationary (D n) (p n) (v n) w) ∂poisson (D n))
      atTop (𝓝 (chi d*g 0+(1-chi d)*(∫ t, f t ∂(liveLaw hd x).law))) := by
  let z := fun n => ((D n:ℝ),p n,v n)
  have T : Tendsto z atTop (𝓝[domain] (atBase (base hd x))) :=
    tendsto_nhdsWithin_iff.mpr ⟨L.prodMk_nhds (P.prodMk_nhds V),
      .of_forall fun n => ⟨hD n,hp n,hv n⟩⟩
  let X := fun n => stationary (D n) (p n) (v n)
  have m n := (stationary_spec (zero_lt_one.trans (hD n)) (hp n) (hv n)).1
  have i (F : ℝ →ᵇ ℝ) n : Integrable (fun w => F (X n w)) (poisson (D n)) :=
    .of_bound (F.continuous.measurable.comp (m n)).aestronglyMeasurable ‖F‖
      (.of_forall fun _ => F.norm_coe_le_norm _)
  have E (F : ℝ →ᵇ ℝ) : Tendsto (fun n => ∫ w in extinct (D n), F (X n w) ∂poisson (D n))
      atTop (𝓝 (chi d*F 0)) := by
    have r := (error_limit hd hD L x.2.1 P hv V F).add ((chi_limit hd hD L).mul_const (F 0))
    rw [zero_add] at r
    refine r.congr fun n => ?_
    unfold error
    rw [integral_sub (i F n).integrableOn (integrable_const _),
      setIntegral_const,smul_eq_mul,chi,sub_add_cancel]
  have W := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ((joint_limit hd x).comp T) f
  have U : Tendsto (fun n => ∫ w, f (X n w) ∂poisson (D n)) atTop
      (𝓝 (chi d*f 0+(1-chi d)*(∫ t, f t ∂(liveLaw hd x).law))) := by
    have e : (∫ t, f t ∂(pm (law hd x) : Measure ℝ)) = chi d*f 0+
        (1-chi d)*(∫ t, f t ∂(liveLaw hd x).law) := by
      simpa only [sub_sub_cancel] using! Segment.split_test (live_spec hd x)
        f.continuous.measurable (K := ‖f‖) fun _ => f.norm_coe_le_norm _
    rw [← e]
    refine W.congr fun n => ?_
    have j : (field (z n) : Measure ℝ) = (poisson (D n)).map (X n) := by
      have t : z n ∈ domain := ⟨hD n,hp n,hv n⟩
      rw [field,dite_eq_left t,field_eq _ t.2]
      simp only [degree,z,Real.toNNReal_coe,physical,X]
    change (∫ u, f u ∂(field (z n) : Measure ℝ)) = _
    rw [j,integral_map (m n).aemeasurable f.continuous.aestronglyMeasurable]
  have J := (E g).add (U.sub (E f))
  rw [add_sub_cancel_left] at J
  exact J.congr fun n => by
    rw [← integral_add_compl (measurable_extinct (hD n)) (i f n),add_sub_cancel_left]

end SparseLaw.Slope.Survival
