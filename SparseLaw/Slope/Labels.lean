module

public import SparseLaw.Slope.Active

@[expose] public section


/-! # Retaining the original survival label through a weak limit

The unregularized atom is identified by the generating function. On
extinction the actual positive-width messages converge to zero almost
surely. Subtraction therefore gives the positive part on the original
survival event, even for moving prices.
-/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Stationary Stationary.Tree
variable {d : ℝ≥0} {l q : ℝ} {v p : ℕ → ℝ}

theorem disappears (hd : 1 < (d:ℝ)) (hl : 0 < l) (P : ∀ᶠ n in atTop, l ≤ p n)
    (hp : ∀ n, 0 < p n) (hv : ∀ n, 0 < v n) (V : Tendsto v atTop (𝓝 0)) :
    ∀ᵐ w ∂poisson d, w ∈ extinct d →
      Tendsto (fun n => stationary d (p n) (v n) w) atTop (𝓝 0) := by
  let X (n : ℕ) := stationary d (p n) (v n)
  have nn : ∀ᵐ w ∂poisson d, ∀ n, 0 ≤ X n w := by
    refine ae_all_iff.mpr fun n => ?_
    have h := stationary_spec (zero_lt_one.trans hd) (hp n) (hv n)
    exact ae_of_ae_map h.1.aemeasurable h.2.1.nonneg
  let A := {w | ¬ (w ∈ extinct d → Tendsto (fun n => X n w) atTop (𝓝 0))}
  rw [ae_iff]
  change poisson d A = 0
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  by_contra n
  obtain ⟨K,k,S,_,e,F⟩ := extinct_small hd hl (lt_of_le_of_ne measureReal_nonneg (Ne.symm n))
  have t : Tendsto (fun n => v n*K) atTop (𝓝 0) := by simpa using V.mul_const K
  have s : A ≤ᵐ[poisson d] S := by
    have f (n : ℕ) : ∀ᵐ w ∂poisson d, l ≤ p n → w ∈ extinct d → w ∉ S → X n w ≤ v n*K := by
      by_cases h : l ≤ p n
      · exact (F _ _ h (hv n)).mono fun _ b _ => b
      · exact .of_forall fun _ h' => False.elim (h h')
    filter_upwards [nn,ae_all_iff.mpr f] with w hw u bad
    by_contra z
    exact bad fun x => squeeze_zero' (.of_forall hw) (P.mono fun n y => u n y x z) t
  exact e.not_ge (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae s))

def marks (d : ℝ≥0) (p v : ℕ → ℝ) (n : ℕ) (w : Env) := stationary d (p n) (v n) w

/-- Weak convergence on both labels, expressed by independent tests.
The parameter s is the actual survival probability of the incoming tree. -/
theorem labeled (hd : 1 < (d:ℝ)) (hq : q ∈ Ioo (0:ℝ) 1)
    (hp : ∀ n, 0 < p n) (P : Tendsto p atTop (𝓝 q))
    (hv : ∀ n, 0 < v n) (V : Tendsto v atTop (𝓝 0)) :
    ∃ (a : RealLaw) (φ : ℕ → ℕ) (s : ℝ) (z b o : RealLaw), StrictMono φ ∧
      Fixed d q 0 a.law ∧ Conditioned d q a s z b o ∧ 1-s = chi d ∧
      ∀ f g : ℝ →ᵇ ℝ, Tendsto (fun n =>
        (∫ w in extinct d, g (marks d p v (φ n) w) ∂poisson d) +
        ∫ w in (extinct d)ᶜ, f (marks d p v (φ n) w) ∂poisson d)
        atTop (𝓝 ((1-s)*g 0 + s*(∫ y, f y ∂z.law))) := by
  obtain ⟨a,φ,hφ,M,F,nz⟩ := select hd hq hp P hv V
  obtain ⟨s,z,b,o,C⟩ := condition hd hq.1 F nz
  have dp := zero_lt_one.trans hd
  have m (n) : Measurable (marks d p v n) := (stationary_spec dp (hp n) (hv n)).1
  have split := C.marks
  have eq : 1-s = chi d := by
    have e := split.atom.symm.trans (atom hd hq.1 F nz)
    apply_fun ENNReal.toReal at e
    rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr split.le),
      ENNReal.toReal_ofReal (show 0 ≤ chi d from measureReal_nonneg)] at e
  have A := measurable_extinct hd
  have E := disappears hd (half_pos hq.1) (P.eventually (le_mem_nhds (half_lt_self hq.1))) hp hv V
  have L (f : ℝ →ᵇ ℝ) : Tendsto (fun n =>
      ∫ w in extinct d, f (marks d p v (φ n) w) ∂poisson d) atTop (𝓝 ((1-s)*f 0)) := by
    have e : (1-s)*f 0 = ∫ _w in extinct d, f 0 ∂poisson d := by
      rw [eq,setIntegral_const,smul_eq_mul]; rfl
    rw [e]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (f.continuous.measurable.comp (m _)).aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall fun _ => f.norm_coe_le_norm _) ?_
    filter_upwards [ae_restrict_of_ae E,ae_restrict_mem A] with w h i
    exact f.continuous.continuousAt.tendsto.comp ((h i).comp hφ.tendsto_atTop)
  refine ⟨a,φ,s,z,b,o,hφ,F,C,eq,fun f g => ?_⟩
  have U : Tendsto (fun n => ∫ w, f (marks d p v (φ n) w) ∂poisson d) atTop
      (𝓝 ((1-s)*f 0 + s*(∫ y, f y ∂z.law))) := by
    have i : Integrable f (Measure.dirac (0:ℝ)) := integrable_dirac (by simp)
    have j : Integrable f z.law := .of_bound f.continuous.aestronglyMeasurable ‖f‖
      (.of_forall fun y => f.norm_coe_le_norm y)
    have e : (∫ y, f y ∂a.law) = (1-s)*f 0 + s*(∫ y, f y ∂z.law) := by
      rw [split.law, integral_add_measure (i.smul_measure ENNReal.ofReal_ne_top)
        (j.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
        ENNReal.toReal_ofReal (sub_nonneg.mpr split.le), ENNReal.toReal_ofReal split.pos.le,
        integral_dirac,smul_eq_mul,smul_eq_mul]
    rw [← e]
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp M f).congr fun n =>
      integral_map (m _).aemeasurable f.continuous.aestronglyMeasurable
  have H := (L g).add (U.sub (L f))
  rw [add_sub_cancel_left] at H
  refine H.congr fun n => ?_
  have i : Integrable (fun w => f (marks d p v (φ n) w)) (poisson d) :=
    .of_bound (f.continuous.measurable.comp (m _)).aestronglyMeasurable ‖f‖
      (.of_forall fun _ => f.norm_coe_le_norm _)
  rw [← integral_add_compl A i,add_sub_cancel_left]

end SparseLaw.Slope.Survival
