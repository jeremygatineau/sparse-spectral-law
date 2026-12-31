module

public import SparseLaw.Flow.AtomLimit
public import SparseLaw.Flow.AtomCompact
public import SparseLaw.Flow.Unordered
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! Approximate flows at the target throughput. We keep just a symmetric edge
rule. Its mean load is close to the target from below, while the mean larger
load of the two sides is close from above. Both tests survive averaging. The rule
is unordered, since the regularized weight has an unordered version. -/
open MeasureTheory Filter Topology Set Real
open scoped NNReal
noncomputable section
namespace SparseLaw.Flow
open Stationary Stationary.Tree MatrixEdge SpectralEdge

/-- The larger of the two loads for a symmetric edge rule. -/
def peak (f : Edge → ℝ) (w : Star) := max (incident f w) (incident f w.swap)

/-- At tolerance zero these conditions force the two loads to coincide. -/
structure Approx (d : ℝ≥0) (t : ℝ) (n : ℕ) (f : Edge → ℝ) : Prop where
  meas : Measurable f
  unit : ∀ᵐ e ∂edges d, f e ∈ Icc (0:ℝ) 1
  symm : ∀ e, f e.swap = f e
  free : Unordered f
  load : ∀ᵐ w ∂roots d, incident f w ∈ Icc (0:ℝ) 1
  lower : t - tol n ≤ ∫ w, incident f w ∂roots d
  upper : (∫ w, peak f w ∂roots d) ≤ t + tol n

variable {d : ℝ≥0} {t : ℝ} {n m : ℕ} {f g : Edge → ℝ}

lemma measurable_peak (mf : Measurable f) : Measurable (peak f) :=
  (measurable_incident mf).max ((measurable_incident mf).comp measurable_swap)

lemma peak_unit (h : ∀ᵐ w ∂roots d, incident f w ∈ Icc (0:ℝ) 1) :
    ∀ᵐ w ∂roots d, peak f w ∈ Icc (0:ℝ) 1 := by
  filter_upwards [h,(swap_roots d).quasiMeasurePreserving.ae h] with w a b
  exact ⟨a.1.trans (le_max_left _ _), max_le a.2 b.2⟩

lemma Approx.mono (h : n ≤ m) (F : Approx d t m f) : Approx d t n f :=
  ⟨F.meas,F.unit,F.symm,F.free,F.load,(sub_le_sub_left (tol_anti h) t).trans F.lower,
    F.upper.trans (add_le_add_right (tol_anti h) t)⟩

lemma Approx.mid (F : Approx d t n f) (G : Approx d t n g) :
    Approx d t n (fun e => (f e+g e)/2) := by
  let u := fun e => (f e+g e)/2
  have mu : Measurable u := (F.meas.add G.meas).div_const _
  have E (w) : incident u w = (incident f w + incident g w)/2 := by
    simp [incident,u,← Finset.sum_div, Finset.sum_add_distrib]
  have h : ∀ᵐ w ∂roots d, incident u w ∈ Icc (0:ℝ) 1 := by
    filter_upwards [F.load,G.load] with w a b
    rw [E]
    exact ⟨by linarith [a.1,b.1],by linarith [a.2,b.2]⟩
  refine ⟨mu,?_,fun e => by simp only [F.symm,G.symm],
    fun e e' h k => by simp only [F.free e e' h k,G.free e e' h k],h,?_,?_⟩
  · filter_upwards [F.unit,G.unit] with e a b
    exact ⟨by linarith [a.1,b.1],by linarith [a.2,b.2]⟩
  · change _ ≤ ∫ w, incident u w ∂roots d
    simp_rw [E]
    rw [integral_div,integral_add (unit_int (measurable_incident F.meas) F.load)
      (unit_int (measurable_incident G.meas) G.load)]
    linarith [F.lower,G.lower]
  · have i := unit_int (measurable_peak F.meas) (peak_unit F.load)
    have j := unit_int (measurable_peak G.meas) (peak_unit G.load)
    calc
      (∫ w, peak u w ∂roots d) ≤ ∫ w, (peak f w+peak g w)/2 ∂roots d := by
        refine integral_mono (unit_int (measurable_peak mu) (peak_unit h)) ((i.add j).div_const _) ?_
        intro w
        simp only [peak,E]
        exact max_le (by gcongr; exact le_max_left _ _; exact le_max_left _ _)
          (by gcongr; exact le_max_right _ _; exact le_max_right _ _)
      _ ≤ _ := by rw [integral_div,integral_add i j]; linarith [F.upper,G.upper]

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]

lemma approx_exists (hd : 1 < (d:ℝ)) (hw : ModelEdge.Weak d μ) (n : ℕ) :
    ∃ f, Approx d (1-μ.real {0}) n f := by
  have hε := div_pos (tol_pos n) (by norm_num : (0:ℝ)<3)
  obtain ⟨q,hq,hl,hc,ha,-⟩ := small_q hd hw hε
  obtain ⟨η,he,hm,hr⟩ := ((show ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y from self_mem_nhdsWithin).and
    ((monomer_small hd hq hl hε).and (Metric.tendsto_nhds.mp (regularized_limit hd hw hq hc) _ hε))).exists
  rw [Real.dist_eq] at hr
  let x := stationary d q η
  let r := diag d q η x
  let a := fun w => η*full d q η x w
  have hd₀ := zero_lt_one.trans hd
  obtain ⟨y,my,ey,free⟩ := occ_unordered hd₀ hq he
  let p := occ d y
  have S := stationary_solution hd₀ hq he
  have M := S.monomer he
  have ep : p =ᵐ[edges d] occ d x := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ey,
      Measure.quasiMeasurePreserving_snd.ae ey] with e a b
    simp only [p,occ,a,b,x]
  have bp : ∀ᵐ e ∂edges d, p e ∈ Icc (0:ℝ) 1 := by
    filter_upwards [ep,S.occ_mem] with e k h; rw [k]; exact ⟨h.1,h.2.le⟩
  have budget : ∀ᵐ w ∂roots d, r w + a w + incident p w = 1 := by
    filter_upwards [S.budget,ae_cut ep] with w h k
    rw [show incident p w = incident (occ d x) w from Finset.sum_congr rfl k]; exact h
  have h : ∀ᵐ w ∂roots d, incident p w ∈ Icc (0:ℝ) 1 := by
    filter_upwards [budget,S.diag_mem,M,ae_cut bp] with w E b c k
    exact ⟨Finset.sum_nonneg fun i hi => (k i hi).1, by unfold r a x at E; linarith [b.1,c.1]⟩
  have mp : Measurable p := measurable_occ my
  refine ⟨p,mp,bp,occ_swap,free,h,?_,?_⟩
  · have ia : Integrable a (roots d) := unit_int
      (measurable_const.mul (measurable_full S.meas)) M
    have E : incident p =ᵐ[roots d] fun w => 1 - r w - a w := by
      filter_upwards [budget] with w e; linarith
    have j : Integrable (fun w => 1 - r w) (roots d) := (integrable_const _).sub S.int_diag
    rw [integral_congr_ae E, integral_sub j ia, integral_sub (integrable_const _) S.int_diag,
      integral_const,probReal_univ,one_smul,integral_diag hd₀ hq he]
    unfold a x
    linarith [(abs_lt.mp hr).2,(abs_lt.mp ha).2]
  · calc
      (∫ w, peak p w ∂roots d) ≤ ∫ w, 1-r w ∂roots d := by
        refine integral_mono_ae (unit_int (measurable_peak mp) (peak_unit h))
          ((integrable_const _).sub S.int_diag) ?_
        filter_upwards [budget,M,(swap_roots d).quasiMeasurePreserving.ae budget,
          (swap_roots d).quasiMeasurePreserving.ae M] with w e m e' m'
        change r w.swap + a w.swap + _ = 1 at e'
        rw [show r w.swap = r w from diag_swap w] at e'
        change 0 ≤ a w ∧ _ at m
        change 0 ≤ a w.swap ∧ _ at m'
        change max (incident p w) (incident p w.swap) ≤ 1-r w
        exact max_le (by linarith [m.1]) (by linarith [m'.1])
      _ ≤ _ := by
        unfold r x
        rw [integral_sub (integrable_const _) S.int_diag,integral_const,probReal_univ,one_smul,
          integral_diag hd₀ hq he]
        linarith [(abs_lt.mp hr).1,(abs_lt.mp ha).1,tol_pos n]

end SparseLaw.Flow
