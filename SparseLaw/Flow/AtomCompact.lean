module

public import SparseLaw.Flow.AtomCost
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! Compactness for a nested sequence of approximate budgets.
Near-minimizers of squared norm are Cauchy by the parallelogram law.
Taking a subsequence gives convergence at almost every edge. -/
open MeasureTheory Filter Topology Set
open scoped NNReal
noncomputable section
namespace SparseLaw.Flow

def tol (n : ℕ) : ℝ := 1 / (n+1:ℝ)
lemma tol_pos (n) : 0 < tol n := by unfold tol; positivity
lemma tol_zero : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
lemma tol_anti : Antitone tol := by
  intro n m h
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)

private lemma nested_limit {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A : ℕ → Set E) (ne : ∀ n, (A n).Nonempty) (anti : Antitone A)
    (bd : ∀ n, ∀ x ∈ A n, ‖x‖ ≤ 1)
    (mid : ∀ n, ∀ x ∈ A n, ∀ y ∈ A n, (1/2:ℝ) • (x+y) ∈ A n) :
    ∃ u : ℕ → E, (∀ n, u n ∈ A n) ∧ ∃ v, Tendsto u atTop (𝓝 v) := by
  let B := fun n => (fun x : E => ‖x‖^2) '' A n
  let b := fun n => sInf (B n)
  have low n : BddBelow (B n) := ⟨0, by rintro _ ⟨x,_,rfl⟩; exact sq_nonneg _⟩
  have bn n : (B n).Nonempty := (ne n).image _
  have mo : Monotone b := fun _ _ h => csInf_le_csInf (low _) (bn _) (image_mono (anti h))
  have up : BddAbove (range b) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n,rfl⟩
    obtain ⟨x,hx⟩ := ne n
    exact (csInf_le (low n) (mem_image_of_mem _ hx)).trans (by nlinarith [norm_nonneg x, bd n x hx])
  have sel n : ∃ x ∈ A n, ‖x‖^2 < b n + tol n := by
    obtain ⟨_,⟨x,hx,rfl⟩,e⟩ := exists_lt_of_csInf_lt (bn n) (lt_add_of_pos_right (b n) (tol_pos n))
    exact ⟨x,hx,e⟩
  choose u hu h using sel
  refine ⟨u,hu,cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr ?_)⟩
  intro ε he
  have t := tendsto_atTop_ciSup mo up
  obtain ⟨N,hN,k⟩ := ((t.eventually_const_lt (sub_lt_self _ (by positivity : 0 < ε^2/8))).and
    (tol_zero.eventually_lt_const (by positivity : 0 < ε^2/8))).exists
  refine ⟨N, fun n hn => ?_⟩
  have l : b N ≤ ‖(1/2:ℝ) • (u n + u N)‖^2 :=
    csInf_le (low N) (mem_image_of_mem _ (mid N _ (anti hn (hu n)) _ (hu N)))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<1/2)] at l
  rw [dist_eq_norm]
  nlinarith [parallelogram_law_with_norm ℝ (u n) (u N), h n, h N, tol_anti hn, le_ciSup up n,
    norm_nonneg (u n-u N)]

/-- For nested midpoint-stable conditions on bounded measurable functions,
one can choose a sequence meeting them and converging almost everywhere. -/
lemma bounded_selection {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (P : ℕ → (α → ℝ) → Prop) (ne : ∀ n, ∃ f, P n f)
    (anti : ∀ {n m}, n ≤ m → ∀ f, P m f → P n f)
    (bd : ∀ n f, P n f → Measurable f ∧ ∀ᵐ e ∂μ, f e ∈ Icc (0:ℝ) 1)
    (mid : ∀ n f g, P n f → P n g → P n (fun e => (f e+g e)/2)) :
    ∃ (u : ℕ → α → ℝ) (v : α → ℝ), (∀ n, P n (u n)) ∧ Measurable v ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ e ∂μ, Tendsto (fun n => u (φ n) e) atTop (𝓝 (v e)) := by
  let A := fun n => {u : Lp ℝ 2 μ | ∃ f, P n f ∧ u =ᵐ[μ] f}
  have bound n f (h : P n f) : ∀ᵐ e ∂μ, ‖f e‖ ≤ 1 :=
    (bd n f h).2.mono fun _ k => by rw [Real.norm_of_nonneg k.1]; exact k.2
  have an n : (A n).Nonempty := by
    obtain ⟨f,hf⟩ := ne n
    have m : MemLp f 2 μ := .of_bound (bd n f hf).1.aestronglyMeasurable 1 (bound n f hf)
    exact ⟨m.toLp f,f,hf,m.coeFn_toLp⟩
  have am : Antitone A := by
    rintro n m h u ⟨f,hf,e⟩
    exact ⟨f,anti h _ hf,e⟩
  have ab : ∀ n, ∀ u ∈ A n, ‖u‖ ≤ 1 := by
    rintro n u ⟨f,hf,e⟩
    have a : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1 := by
      filter_upwards [e,bound n f hf] with x hx h; rwa [hx]
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound zero_le_one a
  have ac : ∀ n, ∀ u ∈ A n, ∀ v ∈ A n, (1/2:ℝ) • (u+v) ∈ A n := by
    rintro n u ⟨f,hf,e⟩ v ⟨g,hg,k⟩
    refine ⟨_,mid n _ _ hf hg,?_⟩
    filter_upwards [Lp.coeFn_smul (1/2:ℝ) (u+v), Lp.coeFn_add u v, e, k] with x a b c d
    rw [a,Pi.smul_apply,smul_eq_mul,b,Pi.add_apply,c,d]; ring
  obtain ⟨u,hu,v,t⟩ := nested_limit A an am ab ac
  choose f hf ef using show ∀ n, ∃ f, P n f ∧ u n =ᵐ[μ] f from hu
  obtain ⟨φ,hφ,h⟩ := (tendstoInMeasure_of_tendsto_Lp t).exists_seq_tendsto_ae
  refine ⟨f,v,hf,(Lp.stronglyMeasurable v).measurable,φ,hφ,?_⟩
  filter_upwards [h, ae_all_iff.mpr ef] with e he k
  exact he.congr' (.of_forall fun n => k (φ n))

end SparseLaw.Flow
