module

public import SparseLaw.Slope.MovingField
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Uniform fractional moments while the laws stay near a nonzero stationary law

A closed interval about zero has small enough mass for the limiting input.
Weak convergence preserves the strict inequality locally. This is a bound
at positive width, established before any compactness in the degree.
-/
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Moving
open PoissonLaw Stationary LogInsert
variable (b : Base) {r : ℝ}

lemma mass_limit_zero :
    Tendsto (fun n : ℕ => b.inputs.real (Icc 0 (1/((n:ℝ)+1)))) atTop
      (𝓝 (b.inputs.real {0})) := by
  let v (n : ℕ) := 1/((n:ℝ)+1)
  have p n : 0 < v n := by unfold v; positivity
  have U : ⋂ n, Icc 0 (v n) = {(0:ℝ)} := by
    ext x
    simp only [mem_iInter,mem_Icc,mem_singleton_iff]
    refine ⟨fun h => le_antisymm (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n => (h n).2)) (h 0).1, fun h n => h.symm ▸ ⟨le_rfl,(p n).le⟩⟩
  have t := tendsto_measure_iInter_atTop (μ := b.inputs) (s := fun n => Icc 0 (v n))
    (fun _ => measurableSet_Icc.nullMeasurableSet)
    (fun i j e => Icc_subset_Icc le_rfl (by unfold v; gcongr)) ⟨0,measure_ne_top _ _⟩
  rw [U] at t
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp t

lemma small_power : ∃ r ∈ Ioc (0:ℝ) 1, b.inputs.real {0} * factor b.d b.q r < 1 := by
  have e : ContinuousAt (fun r => b.inputs.real {0} * factor b.d b.q r) 0 := by
    have h := b.dp
    have p := b.hq
    unfold factor
    fun_prop (disch := positivity)
  have g : b.inputs.real {0} * factor b.d b.q 0 < 1 := by
    simpa [factor,mul_comm] using b.gap
  have v : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  exact (v.and ((e.eventually (gt_mem_nhds g)).filter_mono nhdsWithin_le_nhds)).exists

lemma margin (e : b.inputs.real {0} * factor b.d b.q r < 1) :
    ∃ c > (0:ℝ), ∃ θ < (1:ℝ), ∀ᶠ z : Data in 𝓝 (atBase b,pm b.a),
      (input z : Measure ℝ).real (Icc 0 c) * factor (degree z.1) z.1.2.1 r ≤ θ := by
  have F : 0 < factor b.d b.q r := by have := b.dp; have := b.hq; unfold factor; positivity
  obtain ⟨R,h,j⟩ := exists_between ((lt_div_iff₀ F).mpr e)
  obtain ⟨n,k⟩ := ((mass_limit_zero b).eventually (gt_mem_nhds h)).exists
  let c := 1/((n:ℝ)+1)
  have c0 : 0 < c := by unfold c; positivity
  have eR : b.inputs (Icc 0 c) < ENNReal.ofReal R := (ENNReal.lt_ofReal_iff_toReal_lt
    (measure_ne_top _ _)).mpr k
  have R0 := (show 0 ≤ b.inputs.real {0} from measureReal_nonneg).trans_lt h
  have A : ∀ᶠ z : Data in 𝓝 (atBase b,pm b.a),
      (input z : Measure ℝ) (Icc 0 c) < ENNReal.ofReal R :=
    eventually_lt_of_limsup_lt ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
      (weak_input b) isClosed_Icc).trans_lt eR)
  obtain ⟨θ,q,w⟩ := exists_between ((lt_div_iff₀ F).mp j)
  have V : Tendsto (fun z : Data => R * factor (degree z.1) z.1.2.1 r)
      (𝓝 (atBase b,pm b.a)) (𝓝 (R*factor b.d b.q r)) := by
    have p : ContinuousAt (fun z : Data => R * factor (degree z.1) z.1.2.1 r) (atBase b,pm b.a) := by
      have i := b.hq
      have j := b.dp
      unfold factor
      unfold degree
      fun_prop (disch := first | exact i.ne' | exact Or.inl (one_div_ne_zero i.ne') | exact Or.inl (by simp [atBase,j.ne']) | positivity)
    simpa only [degree_at,atBase,degree,Real.toNNReal_coe] using p.tendsto
  refine ⟨c,c0,θ,w,?_⟩
  have Q : ∀ᶠ z : Data in 𝓝 (atBase b,pm b.a), 0 < z.1.2.1 :=
    ((continuous_fst.snd.fst).tendsto _).eventually (lt_mem_nhds b.hq)
  filter_upwards [A,Q,V.eventually (gt_mem_nhds q)] with z a i l
  have u := ENNReal.toReal_le_of_le_ofReal R0.le a.le
  exact (mul_le_mul_of_nonneg_right u (by unfold factor; positivity)).trans l.le

theorem local_bound (hr : r ∈ Ioc (0:ℝ) 1)
    (e : b.inputs.real {0} * factor b.d b.q r < 1) :
    ∃ K > (0:ℝ), ∀ᶠ z : Data in 𝓝 (atBase b,pm b.a),
      z.1 ∈ domain → Fixed (degree z.1) z.1.2.1 z.1.2.2 (z.2 : Measure ℝ) →
      moment (asLaw z.2) r ≤ K := by
  obtain ⟨c,p,θ,l,H⟩ := margin b e
  have hp := half_pos b.hq
  have u := sub_pos.mpr l
  refine ⟨((1/c)^r+(1/(b.q/2))^r)/(1-θ),by positivity,?_⟩
  have Q : ∀ᶠ z : Data in 𝓝 (atBase b,pm b.a), b.q/2 < z.1.2.1 :=
    ((continuous_fst.snd.fst).tendsto _).eventually (lt_mem_nhds (half_lt_self b.hq))
  have V : ∀ᶠ z : Data in 𝓝 (atBase b,pm b.a), z.1.2.2 < 1 :=
    ((continuous_fst.snd.snd).tendsto _).eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))
  filter_upwards [H,Q,V] with z h q v i F
  let a := asLaw z.2
  have m : 0 ≤ moment a r :=
    integral_nonneg_of_ae (F.nonneg.mono fun _ g => Real.rpow_nonneg g r)
  have j : (1/z.1.2.1)^r * z.1.2.2^r ≤ (1/(b.q/2))^r :=
    (mul_le_of_le_one_right (Real.rpow_nonneg (one_div_nonneg.mpr (hp.trans q).le) r)
      (Real.rpow_le_one i.2.2.le v.le hr.1.le)).trans
        (Real.rpow_le_rpow (one_div_nonneg.mpr (hp.trans q).le)
          (one_div_le_one_div_of_le hp q.le) hr.1.le)
  have J := width_step (a := a) (dp i) i.2.1 i.2.2 hr p F
  have k := J.trans (add_le_add (add_le_add le_rfl j) (mul_le_mul_of_nonneg_right h m))
  rw [le_div_iff₀ u]
  linarith only [k]

end SparseLaw.Slope.Survival.Moving
