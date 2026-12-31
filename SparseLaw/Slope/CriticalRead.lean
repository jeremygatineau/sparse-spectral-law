module

public import SparseLaw.Slope.CriticalPay

@[expose] public section


/-! # Integrate the response under independent log laws -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.Survival.Critical
open Stationary PoissonLaw LogInsert Slightly

def read (k : Test) (z : ℝ × ℝ) := k (z.1+z.2)
lemma read_cont (k : Test) : Continuous (read k) :=
  k.continuous.comp (continuous_fst.add continuous_snd)
lemma read_int (k : Test) (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] :
    Integrable (read k) μ := .of_bound (read_cont k).aestronglyMeasurable ‖k‖
      (.of_forall fun _ => k.norm_coe_le_norm _)

lemma read_limit {μ : ℕ → ProbabilityMeasure (ℝ × ℝ)} {ν : ProbabilityMeasure (ℝ × ℝ)}
    (h : Tendsto μ atTop (𝓝 ν)) {g : ℕ → Test} {f : Test} (m : Tendsto g atTop (𝓝 f)) :
    Tendsto (fun n => ∫ z, read (g n) z ∂(μ n : Measure (ℝ × ℝ))) atTop
      (𝓝 (∫ z, read f z ∂(ν : Measure (ℝ × ℝ)))) := by
  let F : (ℝ × ℝ) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨read f,read_cont f⟩
    (‖f‖ + ‖f‖) fun x y => (dist_le_norm_add_norm _ _).trans
      (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
  have v := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h F
  have j : Tendsto (fun n => (∫ z, read (g n) z ∂(μ n : Measure (ℝ × ℝ))) -
      ∫ z, F z ∂(μ n : Measure (ℝ × ℝ))) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ (show Tendsto (fun n => ‖g n - f‖) atTop (𝓝 0) by
      simpa using (m.sub (tendsto_const_nhds (x := f))).norm)
    intro n
    change ‖(∫ z, read (g n) z ∂(μ n : Measure (ℝ × ℝ))) -
      ∫ z, read f z ∂(μ n : Measure (ℝ × ℝ))‖ ≤ _
    rw [← integral_sub (read_int _ _) (read_int _ _)]
    refine (norm_integral_le_of_norm_le_const (C := ‖g n-f‖) ?_).trans_eq (by simp)
    exact .of_forall fun z => (g n-f).norm_coe_le_norm (z.1+z.2)
  simpa only [zero_add,sub_add_cancel] using! j.add v

lemma recover_integral (L : Lists) (z : RealLaw) (k : C1) :
    (∫ v, k.val v ∂(logLaw z : Measure ℝ)) =
      ∫ y, read (L.shortResponse k).val y ∂(logLaw z : Measure ℝ).prod (logLaw L.gain : Measure ℝ) := by
  rw [integral_prod _ (read_int _ _)]
  refine integral_congr_ae (.of_forall fun u => ?_)
  change k.val u = ∫ y, (L.shortResponse k).val (u+y) ∂L.gain.law.map log
  rw [integral_map measurable_log.aemeasurable (by fun_prop)]
  exact (L.restore k u).symm

lemma recover_norm (L : Lists) (k : C1) : ‖k.val‖ ≤ ‖(L.shortResponse k).val‖ := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro u
  rw [← L.restore k u]
  exact (norm_integral_le_of_norm_le_const (C := ‖(L.shortResponse k).val‖)
    (.of_forall fun _ => (L.shortResponse k).val.norm_coe_le_norm _)).trans_eq (by simp)

variable {x : ℝ} (P : Critical x)

def average (p : 0 < x) :=
  ∫ z, read (response p).val z ∂(logLaw (cubicLaw p) : Measure ℝ).prod
    (logLaw (Cubic.lengthLaw (x-1)) : Measure ℝ)

theorem mean_limit (k : ℕ → C1)
    (h : ∀ n, (P.b n).probe.system 1 (k n) = (P.b n).probe.forcing) :
    Tendsto (fun n => ∫ v, (k n).val v ∂(logLaw (P.z n) : Measure ℝ))
      atTop (𝓝 (average P.pos)) := by
  have m := (ProbabilityMeasure.continuous_prod.tendsto _).comp
    (P.live_logs.prodMk_nhds P.gain_limit_logs)
  exact (read_limit m (P.response_values k h)).congr fun n =>
    (recover_integral (P.selected n) (P.z n) (k n)).symm

end SparseLaw.Slope.Survival.Critical
