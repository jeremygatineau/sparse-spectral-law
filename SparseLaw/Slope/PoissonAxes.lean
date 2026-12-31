module

public import SparseLaw.Slope.AxisDrift
public import SparseLaw.Slope.SplitResponse

@[expose] public section


/-! # Both Poisson axes have the same strictly subunit mass -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open Slightly Skipped
local notation "E" => ENNReal.ofReal
variable (L : Lists)

def axis := L.scale * ((1-L.s)*L.s)
def height := (L.d:ℝ)*L.s/(1-L.d*(1-L.s))

lemma atom_real : L.inputs.real {0} = 1-L.s := by
  rw [Measure.real,L.atom,ENNReal.toReal_ofReal]
  rw [← L.chi]
  exact (exp_pos _).le

lemma axes_mass {A : Set (ℝ × ℝ)} (m : MeasurableSet A) (t : (0,0) ∈ A)
    (e : L.pair.real A = 1-L.s) :
    L.data.μ.real (A ×ˢ (univ : Set ℝ)) = L.axis := by
  have v : L.both.real A = (1-L.s)*L.s := by
    have i := L.split_mean (f := A.indicator (1 : ℝ × ℝ → ℝ)) ((integrable_const _).indicator m)
    rw [integral_indicator_one m,indicator_of_mem t,integral_indicator_one m,e] at i
    simp only [Pi.one_apply] at i; linarith
  change ((E L.scale • L.both.prod L.gain.law) (A ×ˢ univ)).toReal = _
  rw [smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal L.sp.le,
    Measure.prod_prod,measure_univ (μ := L.gain.law),mul_one]
  exact congrArg (L.scale * ·) v

lemma axes : L.data.Axes L.axis L.total := by
  have e : sameZero = (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ) := by
    ext; simp [sameZero]
  have t : otherZero = ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) ×ˢ (univ : Set ℝ) := by
    ext; simp [otherZero]
  refine ⟨?_,?_,L.data_mass,?_⟩
  · rw [e]
    exact L.axes_mass (by measurability) (by simp)
      (by rw [pair,measureReal_prod_prod,L.atom_real,probReal_univ,mul_one])
  · rw [t]
    exact L.axes_mass (by measurability) (by simp)
      (by rw [pair,measureReal_prod_prod,L.atom_real,probReal_univ,one_mul])
  have j := (extinction_margin L.hd L.hs L.surv).2.2
  unfold axis scale r
  exact lt_of_eq_of_lt (by ring) j

lemma height_eq : L.height = (L.total-L.axis)/(1-L.axis) := by
  have r := sub_pos.mpr L.lt
  have s := sub_pos.mpr (extinction_margin L.hd L.hs L.surv).1
  have a := sub_pos.mpr L.axes.small
  rw [eq_div_iff a.ne',height,total,axis,scale]
  field_simp
  unfold Lists.r skipProb
  ring

theorem drift :
    ∃ D : L.data.branch.Drift, D.W = gauge (show 0 ≤ L.height from
      L.height_eq.symm ▸ L.axes.nonneg) ∧ D.δ = (1-L.axis)/2 :=
  L.axes.drift L.height_eq

lemma opposite : Nonempty L.data.branch.Opposite := by
  apply L.data.opposite_branch
  have t : L.axis < L.total := by
    unfold axis total
    apply mul_lt_mul_of_pos_left _ L.sp
    nlinarith only [L.hs]
  by_contra e
  have z : ∀ᵐ u ∂L.data.μ, u ∈ otherZero := by
    filter_upwards [L.data.valid,ae_iff.mpr (show L.data.μ {u | ¬ ¬ 0 < u.1.2} = 0 by simpa using e)] with u v w
    exact (le_antisymm (not_lt.mp w) v.2.1)
  have a : L.data.μ.real otherZero = L.data.μ.real univ := by
    rw [Measure.real,Measure.real,measure_congr (z.mono fun u h => iff_of_true h (mem_univ u))]
  rw [L.axes.high,L.axes.total] at a
  exact t.ne a

end SparseLaw.Slope.LogInsert.Lists
