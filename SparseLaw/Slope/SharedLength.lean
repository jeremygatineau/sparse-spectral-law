module

public import SparseLaw.Slope.SharedBranch

@[expose] public section


/-! # One independent length for all prices

The first branch updates the entire vector. In the geometric sum one
index j multiplies coordinate i by (d qᵢ)⁻ʲ. Both the marks and the
branch counts are sampled before this common independent length.
-/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Shared
open PoissonLaw Stationary Slightly
local notation "E" => ENNReal.ofReal
variable {I : Type} [Fintype I] {d : ℝ≥0} {s : ℝ}
    {A Z : Measure (Marks I)} [IsProbabilityMeasure A] [IsProbabilityMeasure Z]

def stretch (d : ℝ≥0) (q : Marks I) (j : ℕ) (z : Marks I) :=
  fun i => ((d:ℝ)*q i)⁻¹^j*z i

def shared (d : ℝ≥0) (q : Marks I) (r : ℝ) (B : Measure (Marks I)) :=
  Measure.sum fun j : ℕ => ((E r)^j*E (1-r)) • B.map (stretch d q j)

omit [Fintype I] in
theorem shared_iff {q : Marks I} {r : ℝ} {B : Measure (Marks I)} (h : r < 1) :
    Z = E (1-r) • B + E r • Z.map (dilation d q) ↔ Z = shared d q r B := by
  refine geometric_map (D := stretch d q) h (mdil d q) ?_ ?_ ?_ ?_
  · intro j; unfold stretch; fun_prop
  · ext; simp [stretch]
  · intro j
    ext; simp only [Function.comp_apply,stretch,dilation,dilate,div_eq_inv_mul,pow_succ,mul_assoc]
  · intro j
    ext; simp only [Function.comp_apply,stretch,dilation,dilate,div_eq_inv_mul,pow_succ',mul_assoc]

theorem common_length [Nonempty I] {q : Marks I} (H : Common s A Z) (F : StationaryAt d q A)
    (hd : 1 < (d:ℝ)) (hq : ∀ i, 0 < q i) :
    s = 1-Real.exp (-(d*s)) ∧ sums d d A = sums (d*s.toNNReal) d Z ∧
    ∃ B : Measure (Marks I), IsProbabilityMeasure B ∧
      branching d q s Z = E (s*(1-skipProb d s)) • B ∧
      Z = shared d q (skipProb d s) B := by
  have e := survival H F (zero_lt_one.trans hd) hq
  refine ⟨e,thinning A Z H d,?_⟩
  have l := unroll H F e
  have hs := H.pos
  have j : 0 ≤ skipProb d s := by unfold skipProb; positivity
  have h := (extinction_margin hd hs e).2.1
  have k := sub_pos.mpr h
  have m : branching d q s Z univ = E (s*(1-skipProb d s)) := by
    have i := congrArg (fun μ : Measure (Marks I) => μ univ) l
    simp only [smul_apply,add_apply,smul_eq_mul,Measure.map_apply (mdil d q)
      MeasurableSet.univ,preimage_univ,measure_univ,mul_one] at i
    apply (ENNReal.add_left_inj (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := s))
      (ENNReal.ofReal_ne_top (r := skipProb d s)))).mp
    rw [← i,← ENNReal.ofReal_mul hs.le,← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  let a := E (s*(1-skipProb d s))
  have a0 := (ENNReal.ofReal_pos.mpr (mul_pos hs k)).ne'
  let B := a⁻¹ • branching d q s Z
  have b : IsProbabilityMeasure B := by
    constructor
    rw [show B = a⁻¹ • branching d q s Z from rfl,smul_apply,smul_eq_mul,m]
    exact ENNReal.inv_mul_cancel a0 ENNReal.ofReal_ne_top
  have v : branching d q s Z = a • B := by
    unfold B
    rw [smul_smul, ENNReal.mul_inv_cancel a0 ENNReal.ofReal_ne_top,one_smul]
  refine ⟨B,b,v,(shared_iff h).mp (cancel_scale hs ?_)⟩
  unfold a at v
  generalize B = W at v ⊢
  rw [l,v,smul_add,smul_smul,smul_smul,ENNReal.ofReal_mul hs.le]

end SparseLaw.Slope.Survival.Shared
