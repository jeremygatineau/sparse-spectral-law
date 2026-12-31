module

public import SparseLaw.Flow.AtomApprox
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! The zero atom equals one minus the maximum flow throughput. Almost sure
convergence on edges passes to the finite incident lists by insertion. The
mean of the larger load is squeezed to the mean load, forcing equality of
the row and column loads. This gives an attaining measurable flow. Pointwise upper
limits keep the rule symmetric and independent of the orders of the lists. -/
open MeasureTheory Filter Topology Set
open scoped NNReal
noncomputable section
namespace SparseLaw.Flow
open SpectralEdge
variable {d : ℝ≥0} {t : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]

private lemma unit_convergence {α : Type} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {u : ℕ → α → ℝ} {v : α → ℝ}
    (m : ∀ n, Measurable (u n)) (h : ∀ n, ∀ᵐ e ∂ν, u n e ∈ Icc (0:ℝ) 1)
    (a : ∀ᵐ e ∂ν, Tendsto (fun n => u n e) atTop (𝓝 (v e))) :
    (∀ᵐ e ∂ν, v e ∈ Icc (0:ℝ) 1) ∧
    Tendsto (fun n => ∫ e, u n e ∂ν) atTop (𝓝 (∫ e, v e ∂ν)) := by
  constructor
  · filter_upwards [a,ae_all_iff.mpr h] with e he k
    exact isClosed_Icc.mem_of_tendsto he (.of_forall k)
  exact tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (m n).aestronglyMeasurable) (integrable_const _) (fun n =>
      (h n).mono fun _ k => by rw [Real.norm_of_nonneg k.1]; exact k.2) a

/-- Vanishing gap between the two mean loads gives exact conservation. -/
private lemma exact_budget {f : Edge → ℝ} (mf : Measurable f)
    (load : ∀ᵐ w ∂roots d, incident f w ∈ Icc (0:ℝ) 1)
    (lo : t ≤ ∫ w, incident f w ∂roots d) (hi : (∫ w, peak f w ∂roots d) ≤ t) :
    (∫ w, incident f w ∂roots d) = t ∧ ∀ᵐ w ∂roots d, incident f w = incident f w.swap := by
  have i := unit_int (measurable_incident mf) load
  have j := unit_int (measurable_peak mf) (peak_unit load)
  have le : incident f ≤ peak f := fun _ => le_max_left _ _
  have E := integral_mono i j le
  have a : ∀ᵐ w ∂roots d, peak f w = incident f w := by
    have b : (∫ w, peak f w - incident f w ∂roots d) = 0 := by
      rw [integral_sub j i]; linarith
    have h := (integral_eq_zero_iff_of_nonneg_ae
      (f := fun w => peak f w - incident f w) (.of_forall fun w => sub_nonneg.mpr (le w))
      (j.sub i)).mp b
    exact h.mono fun _ k => sub_eq_zero.mp k
  refine ⟨by linarith,?_⟩
  filter_upwards [a,(swap_roots d).quasiMeasurePreserving.ae a] with w h k
  rw [← h,← k]; simp [peak,max_comm]

/-- The compactness argument needs only symmetric approximate rules. -/
theorem attain (h : ∀ n, ∃ f, Approx d t n f) :
    ∃ s f, IsFlow d s f ∧ (∀ e, f e.swap = f e) ∧ Unordered f ∧ (∫ w, 1-s w ∂roots d) = t := by
  obtain ⟨u,v₀,H,-,φ,hφ,a⟩ := bounded_selection (edges d) (Approx d t) h
    (fun h _ F => F.mono h) (fun _ _ F => ⟨F.meas,F.unit⟩) (fun _ _ _ F G => F.mid G)
  let v := fun e => limsup (fun n => u (φ n) e) atTop
  have mv : Measurable v := .limsup fun n => (H (φ n)).meas
  have sv e : v e.swap = v e := by simp only [v,(H _).symm]
  have fv : Unordered v := fun e e' h k => by simp only [v,(H _).free e e' h k]
  replace a : ∀ᵐ e ∂edges d, Tendsto (fun n => u (φ n) e) atTop (𝓝 (v e)) :=
    a.mono fun e h => by rwa [← h.limsup_eq] at h
  have bv := (unit_convergence (fun n => (H (φ n)).meas) (fun n => (H (φ n)).unit) a).1
  have c : ∀ᵐ w ∂roots d, Tendsto (fun n => incident (u (φ n)) w) atTop (𝓝 (incident v w)) := by
    filter_upwards [ae_cut a] with w hw
    exact tendsto_finsetSum _ hw
  have cp : ∀ᵐ w ∂roots d, Tendsto (fun n => peak (u (φ n)) w) atTop (𝓝 (peak v w)) := by
    filter_upwards [c,(swap_roots d).quasiMeasurePreserving.ae c] with w hw k
    exact hw.max k
  obtain ⟨load,L⟩ := unit_convergence (fun n => measurable_incident (H (φ n)).meas)
    (fun n => (H (φ n)).load) c
  have U := (unit_convergence (fun n => measurable_peak (H (φ n)).meas)
    (fun n => peak_unit (H (φ n)).load) cp).2
  have z := tol_zero.comp hφ.tendsto_atTop
  have lo := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub z) L
    (.of_forall fun n => (H (φ n)).lower)
  have hi := le_of_tendsto_of_tendsto U (tendsto_const_nhds.add z)
    (.of_forall fun n => (H (φ n)).upper)
  rw [sub_zero] at lo
  rw [add_zero] at hi
  obtain ⟨E,k⟩ := exact_budget mv load lo hi
  refine ⟨fun w => 1-incident v w, v, ⟨measurable_const.sub (measurable_incident mv),mv,?_,bv,
    .of_forall fun _ => sub_add_cancel _ _,?_⟩,sv,fv,?_⟩
  · exact load.mono fun _ l => ⟨sub_nonneg.mpr l.2,sub_le_self _ l.1⟩
  · filter_upwards [k] with w hw
    rw [show v ∘ Prod.swap = v from funext sv,hw,sub_add_cancel]
  · simpa using E

/-- The largest throughput is attained by a symmetric rule that ignores all orders. -/
theorem unordered_flow (hd : 1 < (d:ℝ)) (hw : ModelEdge.Weak d μ) :
    ∃ s f, IsFlow d s f ∧ (∀ e, f e.swap = f e) ∧ Unordered f ∧
      (∫ w, 1-s w ∂roots d) = 1-μ.real {0} :=
  attain (approx_exists hd hw)

/-- For every weak limit of the Bernoulli model, one minus its zero mass
is the greatest expected throughput of a measurable Poisson tree flow. -/
theorem zero_atom (hd : 1 < (d:ℝ)) (hw : ModelEdge.Weak d μ) :
    IsGreatest {t : ℝ | ∃ s f, IsFlow d s f ∧ (∫ w, 1-s w ∂roots d) = t}
      (1-μ.real {0}) := by
  refine ⟨(attain (approx_exists hd hw)).imp fun _ ⟨f,F,_,_,e⟩ => ⟨f,F,e⟩,?_⟩
  rintro _ ⟨s,f,F,rfl⟩
  rw [integral_sub (integrable_const _) (unit_int F.ms F.bs),integral_const,probReal_univ,one_smul]
  exact sub_le_sub_left (atom_le_diagonal hd hw F) _

end SparseLaw.Flow
