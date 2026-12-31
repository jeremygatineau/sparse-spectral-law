module

public import SparseLaw.Flow.InsertReal

@[expose] public section


/-! Root and edge observables of a message on the common environment.
The recursion is required only almost surely. The same formulas also
apply to a nonnegative zero-regularizer trial message. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace SparseLaw.Flow
open Stationary Stationary.Tree

variable {d : ℝ≥0} {q η : ℝ} {x : Env → ℝ}

/-- One side's input including the monomer weight. -/
def input (d : ℝ≥0) (η : ℝ) (x : Env → ℝ) (s : Side) :=
  η + (∑ i ∈ Finset.range s.1, x (s.2 i)) / d

/-- The full message at the row of the root. -/
def full (d : ℝ≥0) (q η : ℝ) (x : Env → ℝ) (w : Star) :=
  input d η x w.2 / (q + input d η x w.1 * input d η x w.2)

/-- Diagonal occupancy. -/
def diag (d : ℝ≥0) (q η : ℝ) (x : Env → ℝ) (w : Star) :=
  q / (q + input d η x w.1 * input d η x w.2)

/-- Occupancy on an edge with its two cavity messages. -/
def occ (d : ℝ≥0) (x : Env → ℝ) (e : Edge) := x e.1 * x e.2 / (d + x e.1 * x e.2)

/-- A nonnegative solution of the message recursion on the two lists. -/
structure Solution (d : ℝ≥0) (q η : ℝ) (x : Env → ℝ) : Prop where
  hd : 0 < (d : ℝ)
  hq : 0 < q
  he : 0 ≤ η
  meas : Measurable x
  nn : ∀ᵐ u ∂poisson d, 0 ≤ x u
  eqn : ∀ᵐ w ∂roots d, x (pack w) = full d q η x w

@[fun_prop] lemma measurable_input (mx : Measurable x) : Measurable (input d η x) := by
  apply measurable_from_prod_countable_right
  intro n
  simp only [input]
  fun_prop

@[fun_prop] lemma measurable_full (mx : Measurable x) : Measurable (full d q η x) := by
  unfold full; fun_prop

@[fun_prop] lemma measurable_diag (mx : Measurable x) : Measurable (diag d q η x) := by
  unfold diag; fun_prop

@[fun_prop] lemma measurable_occ (mx : Measurable x) : Measurable (occ d x) := by
  unfold occ; fun_prop

lemma diag_swap (w : Star) : diag d q η x w.swap = diag d q η x w := by
  simp [diag, mul_comm]

lemma occ_swap (e : Edge) : occ d x e.swap = occ d x e := by simp [occ, mul_comm]

lemma input_unpack (b : Bool) (u : Env) :
    input d η x (unpackSide (readAt (sideIndex b) u)) = branchInput offspring d η b x u := by
  rw [branchInput_eq]; rfl

lemma full_unpack (u : Env) : full d q η x (unpack u) = step offspring d q η x x u := by
  simp only [full, unpack, input_unpack, step, message]

lemma solution_of_step (hd : 0 < (d : ℝ)) (hq : 0 < q) (he : 0 ≤ η) (mx : Measurable x)
    (nn : ∀ᵐ u ∂poisson d, 0 ≤ x u) (eqn : x =ᵐ[poisson d] step offspring d q η x x) :
    Solution d q η x := by
  refine ⟨hd,hq,he,mx,nn,?_⟩
  rw [← (unpack_preserving d).map_eq, ae_map_iff measurable_unpack.aemeasurable
    (measurableSet_eq_fun (show Measurable (fun w => x (pack w)) by fun_prop) (measurable_full mx))]
  filter_upwards [eqn] with u hu; simpa only [pack_unpack, full_unpack] using hu

theorem stationary_solution (hd : 0 < (d : ℝ)) (hq : 0 < q) (he : 0 < η) :
    Solution d q η (stationary d q η) := by
  obtain ⟨mx,F,E⟩ := stationary_spec hd hq he
  exact solution_of_step hd hq he.le mx (ae_of_ae_map mx.aemeasurable F.nonneg) E

lemma Solution.input_ge (S : Solution d q η x) :
    ∀ᵐ s ∂sides d, η ≤ input d η x s := by
  have h : ∀ᵐ z ∂lists d, ∀ i, 0 ≤ x (z i) := ae_all_iff.mpr fun i =>
    (show MeasurePreserving (fun z : ℕ → Env => z i) (lists d) (poisson d) from
      ⟨measurable_pi_apply i, infinitePi_eval _ i⟩).quasiMeasurePreserving.ae S.nn
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with s hs
  exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun i _ => hs i) d.coe_nonneg)

lemma Solution.inputs_ge (S : Solution d q η x) :
    ∀ᵐ w ∂roots d, η ≤ input d η x w.1 ∧ η ≤ input d η x w.2 :=
  (Measure.quasiMeasurePreserving_fst.ae S.input_ge).and
    (Measure.quasiMeasurePreserving_snd.ae S.input_ge)

lemma Solution.diag_mem (S : Solution d q η x) :
    ∀ᵐ w ∂roots d, 0 < diag d q η x w ∧ diag d q η x w ≤ 1 := by
  filter_upwards [S.inputs_ge] with w hw
  have hp := mul_nonneg (S.he.trans hw.1) (S.he.trans hw.2)
  have h := add_pos_of_pos_of_nonneg S.hq hp
  exact ⟨div_pos S.hq h, (div_le_one h).mpr (le_add_of_nonneg_right hp)⟩

lemma Solution.occ_mem (S : Solution d q η x) :
    ∀ᵐ e ∂edges d, 0 ≤ occ d x e ∧ occ d x e < 1 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae S.nn,
    Measure.quasiMeasurePreserving_snd.ae S.nn] with e hu hv
  have hp := mul_nonneg hu hv
  have h := add_pos_of_pos_of_nonneg S.hd hp
  exact ⟨div_nonneg hp h.le, (div_lt_one h).mpr (lt_add_of_pos_left _ S.hd)⟩

/-- The mean diagonal is the regularized radial distribution function. -/
theorem integral_diag (hd : 0 < (d : ℝ)) (hq : 0 < q) (he : 0 < η) :
    (∫ w, diag d q η (stationary d q η) w ∂roots d) = regularized d q η := by
  let x := stationary d q η
  have S := stationary_solution hd hq he
  have m := measurable_diag (d := d) (q := q) (η := η) S.meas
  have i : Integrable (diag d q η x) (roots d) :=
    Integrable.mono' (integrable_const (1 : ℝ)) m.aestronglyMeasurable
      (S.diag_mem.mono fun _ h => by rw [Real.norm_of_nonneg h.1.le]; exact h.2)
  rw [← (realization hd).regularized_eq hd hq he, Family.regularized,
    ← (unpack_preserving d).map_eq, integral_map measurable_unpack.aemeasurable m.aestronglyMeasurable]
  have E : (realization hd).inputs q η |>.R q =ᵐ[poisson d]
      fun u => 1 - diag d q η x (unpack u) := by
    filter_upwards [(inputs_law hd hq he).positive he] with u hu
    change (inputs d q η).R q u = _
    simp only [diag, unpack, input_unpack, Inputs.R, x, inputs] at *
    obtain ⟨hu,hv⟩ := hu
    field_simp
    ring
  have J : Integrable (fun u => diag d q η x (unpack u)) (poisson d) :=
    (unpack_preserving d).integrable_comp_of_integrable i
  rw [integral_congr_ae E, integral_sub (integrable_const (1 : ℝ)) J, integral_const]
  simp [x]

end SparseLaw.Flow
