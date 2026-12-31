module

public import SparseLaw.Slope.BranchSigned

@[expose] public section


/-! # Restoring the length to the signed insertion operator

The finite measure already includes the factor d/(1−r₀) and the
exclusion of the empty pair. At degree one it gives mass 2/3 to each
of the two one-mark cases. No independence is required here.
-/
open MeasureTheory Set Filter Topology Real
noncomputable section
namespace SparseLaw.Slope.LogInsert
abbrev Residual := (ℝ × ℝ) × ℝ

structure Skipped where
  d : ℝ
  q : ℝ
  dp : 0 < d
  qp : 0 < q
  μ : Measure Residual
  finite : IsFiniteMeasure μ
  valid : ∀ᵐ z ∂μ, 0 ≤ z.1.1 ∧ 0 ≤ z.1.2 ∧ 0 < z.2

attribute [instance] Skipped.finite
namespace Skipped
variable (P : Skipped)

def tag (b : Bool) (z : Residual) := (b,z)
lemma mt (b : Bool) : Measurable (tag b) := measurable_const.prodMk measurable_id
def both := P.μ.map (tag true) + P.μ.map (tag false)
instance : IsFiniteMeasure P.both := by unfold both; infer_instance

lemma tagged {p : Bool × Residual → Prop}
    (h : ∀ b, ∀ᵐ z ∂P.μ, p (tag b z)) : ∀ᵐ z ∂P.both, p z :=
  ae_add_measure_iff.mpr ⟨ (measurableEmbedding_prodMk_left true).ae_map_iff.mpr (h true),
    (measurableEmbedding_prodMk_left false).ae_map_iff.mpr (h false)⟩

def x (u : ℝ) (z : Residual) := log (z.2 * A P.d P.q 1 z.1.1 z.1.2 (exp u))
def y (u : ℝ) (z : Residual) := log (z.2 * B P.d P.q 1 z.1.1 z.1.2 (exp u))
def c (u : ℝ) (z : Residual) := same P.d P.q 1 z.1.1 z.1.2 (exp u)
def b (u : ℝ) (z : Residual) := cross P.d P.q 1 z.1.1 z.1.2 (exp u)
def next (u : ℝ) (z : Bool × Residual) := if z.1 then P.x u z.2 else P.y u z.2
def coeff (u : ℝ) (z : Bool × Residual) := if z.1 then P.c u z.2 else -P.b u z.2
def change (u : ℝ) (z : Bool × Residual) :=
  if z.1 then P.c u z.2 * (1-P.c u z.2-2*P.b u z.2) else -(P.b u z.2*(1-P.b u z.2))

lemma range (u : ℝ) {z : Residual} (hs : 0 ≤ z.1.1) (hu : 0 ≤ z.1.2) :
    0 ≤ P.c u z ∧ 0 ≤ P.b u z ∧ P.c u z + P.b u z ≤ 1 := by
  obtain ⟨i,j,e,h⟩ := weights P.dp P.qp zero_le_one hs hu (exp_pos u)
  exact ⟨i.le,j,e.trans_le h⟩

def branch : Branch (Bool × Residual) where
  law := P.both
  finite := inferInstance
  next := P.next
  c := P.coeff
  dc := P.change
  mn u := by
    apply measurable_from_prod_countable_right
    intro i
    cases i <;> simp only [next,Bool.false_eq_true,↓reduceIte,x,y,A,B,Q,V] <;> fun_prop
  mc u := by
    apply measurable_from_prod_countable_right
    intro i
    cases i <;> simp only [coeff,Bool.false_eq_true,↓reduceIte,c,b,same,cross,Q,V] <;> fun_prop
  md u := by
    apply measurable_from_prod_countable_right
    intro i
    cases i <;> simp only [change,Bool.false_eq_true,↓reduceIte,c,b,same,cross,Q,V] <;> fun_prop
  regular := by
    apply P.tagged
    intro i
    filter_upwards [P.valid] with z hz
    obtain ⟨s,h,l⟩ := hz
    have dc (v : ℝ) := coefficient_derivatives P.dp P.qp s h v
    have j : Continuous (fun u => P.c u z) :=
      continuous_iff_continuousAt.mpr fun u => (dc u).1.continuousAt
    have k : Continuous (fun u => P.b u z) :=
      continuous_iff_continuousAt.mpr fun u => (dc u).2.continuousAt
    constructor
    · cases i <;> simp only [change,tag,Bool.false_eq_true,↓reduceIte] <;> fun_prop
    intro u
    obtain ⟨a,t,_⟩ := log_derivatives P.dp P.qp zero_le_one s h u l
    obtain ⟨m,n,r⟩ := P.range u s h
    cases i
    · simp only [tag,next,coeff,change,Bool.false_eq_true,↓reduceIte,abs_neg,abs_mul]
      exact ⟨t,(dc u).2.neg,abs_le.mpr ⟨by linarith,by linarith⟩,
        (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)).trans
          (abs_le.mpr ⟨by linarith,by linarith⟩)⟩
    · simp only [tag,next,coeff,change,↓reduceIte,abs_mul]
      exact ⟨a,(dc u).1,abs_le.mpr ⟨by linarith,by linarith⟩,
        (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)).trans
          (abs_le.mpr ⟨by linarith,by linarith⟩)⟩

end Skipped
end SparseLaw.Slope.LogInsert
