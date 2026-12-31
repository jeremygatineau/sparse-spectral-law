module

public import SparseLaw.Slope.SkipNormalize
public import SparseLaw.Slope.CubicNearby

@[expose] public section


/-! # The one-mark part of the residual measure -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.ResidualCounts
open PoissonLaw Survival
local notation "E" => ENNReal.ofReal

def mark (d : ℝ≥0) (z : RealLaw) : RealLaw :=
  ⟨z.law.map (fun y => y / d),(Measure.isProbabilityMeasure_map_iff
    (by fun_prop : Measurable (fun y : ℝ => y / d)).aemeasurable).mpr inferInstance⟩

def axes (m : RealLaw) := m.law.map (fun y => (y,(0:ℝ))) + m.law.map (fun y => ((0:ℝ),y))
instance (m : RealLaw) : IsFiniteMeasure (axes m) := by unfold axes; infer_instance

variable {d : ℝ≥0} {z : RealLaw} (hd : 0 < (d:ℝ)) (p : ∀ᵐ x ∂z.law, 0 < x)

include hd p in
lemma mark_pos : ∀ᵐ x ∂(mark d z).law, 0 < x :=
  (ae_map_iff (by fun_prop : Measurable (fun y : ℝ => y / d)).aemeasurable measurableSet_Ioi).mpr
    (p.mono fun _ h => div_pos h hd)

lemma axes_support {m : RealLaw} (h : ∀ᵐ x ∂m.law, 0 < x) :
    ∀ᵐ z ∂axes m, z ∈ ({((0:ℝ),0)} : Set (ℝ × ℝ))ᶜ := by
  rw [axes,ae_add_measure_iff]
  constructor
  · refine (ae_map_iff (by fun_prop) (measurableSet_singleton _).compl).mpr ?_
    exact h.mono fun _ p => by simp [p.ne']
  · refine (ae_map_iff (by fun_prop) (measurableSet_singleton _).compl).mpr ?_
    exact h.mono fun _ p => by simp [p.ne']

lemma two_blocks (r d : ℝ≥0) (z : RealLaw) :
    E (exp (-r)^2*(r:ℝ)) • axes (mark d z) ≤
      (compound r d 0 z).law.prod (compound r d 0 z).law := by
  let Z := E (exp (-r)) • Measure.dirac (0:ℝ)
  let B := block r d 0 z 1
  let T := tail r d z 1
  let m := (compound r d 0 z).law
  have a : m = Z + T := input_split _ _ _
  have i : B ≤ T := by
    unfold T
    rw [tail_succ]
    exact le_add_of_nonneg_right bot_le
  have j : Z ≤ m := by rw [a]; exact le_add_of_nonneg_right bot_le
  have k : T ≤ m := by rw [a]; exact le_add_of_nonneg_left bot_le
  have : IsFiniteMeasure T := ⟨(k univ).trans_lt (measure_lt_top m _)⟩
  have : IsFiniteMeasure Z := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have one : B.prod Z + Z.prod B ≤ m.prod m := by
    calc
      _ ≤ T.prod m + Z.prod m :=
        add_le_add (Measure.prod_mono i j) (Measure.prod_mono le_rfl (i.trans k))
      _ = m.prod m := by rw [← Measure.add_prod,add_comm,← a]
  suffices E (exp (-r)^2*(r:ℝ)) • axes (mark d z) = B.prod Z + Z.prod B from this ▸ one
  have e : B = E (exp (-r)*(r:ℝ)) • (mark d z).law := block_one r d z
  rw [e]
  unfold Z axes
  rw [Measure.prod_smul_left,Measure.prod_smul_right,Measure.prod_smul_left,
    Measure.prod_smul_right,Measure.prod_dirac,Measure.dirac_prod,smul_smul,smul_smul,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),smul_add]
  ring_nf

include hd p in
theorem lower {s : ℝ} (h : 0 ≤ s) :
    E (exp (-(d*s))^2*(d*s)) • axes (mark d z) ≤ residualLaw d s z := by
  let r := d*s.toNNReal
  have e : (r:ℝ) = d*s := by simp [r,Real.coe_toNNReal _ h]
  have g := Measure.restrict_mono (subset_refl ({((0:ℝ),0)} : Set (ℝ × ℝ))ᶜ) (two_blocks r d z)
  rw [Measure.restrict_eq_self_of_ae_mem
    (Measure.ae_smul_measure (axes_support (mark_pos hd p)) _),e] at g
  exact g

end SparseLaw.Slope.LogInsert.ResidualCounts
