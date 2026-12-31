module

public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section


/-! # Bounded C¹ tests on the log axis

Use the closed graph of differentiation with the maximum norm.
Arzelà–Ascoli gives local uniform convergence of the values in the
unit ball. No compactness of the derivatives is needed.
-/
open Filter Set Topology
open scoped BoundedContinuousFunction NNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert
abbrev Test := ℝ →ᵇ ℝ

def graph : Submodule ℝ (Test × Test) where
  carrier := {f | ∀ x : ℝ, HasDerivAt f.1 (f.2 x) x}
  zero_mem' := fun x => hasDerivAt_const x 0
  add_mem' := fun {_f _g} hf hg x => (hf x).add (hg x)
  smul_mem' := fun a _f h x => (h x).const_mul a

abbrev C1 := ↥graph

namespace C1

def val (f : C1) : Test := f.1.1
def slope (f : C1) : Test := f.1.2

lemma deriv (f : C1) (x : ℝ) : HasDerivAt f.val (f.slope x) x := f.2 x
lemma val_le (f : C1) : ‖f.val‖ ≤ ‖f‖ := le_max_left _ _
lemma slope_le (f : C1) : ‖f.slope‖ ≤ ‖f‖ := le_max_right _ _

instance : CompleteSpace C1 := by
  apply completeSpace_coe_iff_isComplete.mpr
  apply IsClosed.isComplete
  apply isClosed_of_closure_subset
  intro f hf
  obtain ⟨u,h,hu⟩ := mem_closure_iff_seq_limit.mp hf
  exact hasDerivAt_of_tendstoUniformly
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hu.snd_nhds)
    (.of_forall fun i => h i)
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hu.fst_nhds).tendsto_at

lemma lip {f : C1} (h : ‖f‖ ≤ 1) : LipschitzWith 1 f.val := by
  apply lipschitzWith_of_nnNorm_deriv_le fun x => (f.deriv x).differentiableAt
  intro x
  rw [(f.deriv x).deriv]
  exact_mod_cast (f.slope.norm_coe_le_norm x).trans (f.slope_le.trans h)

def family := {f : C(ℝ,ℝ) | LipschitzWith 1 f ∧ ∀ x, ‖f x‖ ≤ 1}

lemma compact : IsCompact family := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have e : ContinuousMap.toFun '' family =
        {f : ℝ → ℝ | (∀ x y, dist (f x) (f y) ≤ dist x y) ∧ ∀ x, ‖f x‖ ≤ 1} := by
      ext f
      constructor
      · rintro ⟨g,h,rfl⟩
        exact ⟨fun x y => by simpa using h.1.dist_le_mul x y,h.2⟩
      · intro h
        have H : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y => by simpa using h.1 x y
        exact ⟨⟨f,H.continuous⟩,⟨H,h.2⟩,rfl⟩
    rw [e]
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : ℝ => isCompact_Icc
      (a := (-1:ℝ)) (b := 1)) ?_ ?_
    · simp only [ofPred_and,ofPred_forall]
      exact (isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le ((continuous_apply _).dist (continuous_apply _)) continuous_const).inter
        (isClosed_iInter fun x => isClosed_le (continuous_apply _).norm continuous_const)
    · intro f h x _
      exact abs_le.mp (h.2 x)
  · exact (LipschitzWith.uniformEquicontinuous _ 1 (fun f => f.2.1)).equicontinuous

theorem subseq {f : ℕ → C1} (h : ∀ n, ‖f n‖ ≤ 1) :
    ∃ (g : Test) (φ : ℕ → ℕ), StrictMono φ ∧ ‖g‖ ≤ 1 ∧
      ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun n => (f (φ n)).val) g atTop K := by
  let u (n : ℕ) : C(ℝ,ℝ) := ⟨(f n).val,(f n).val.continuous⟩
  have a (n : ℕ) : u n ∈ family :=
    ⟨lip (h n),fun x => ((f n).val.norm_coe_le_norm x).trans ((f n).val_le.trans (h n))⟩
  obtain ⟨g,hg,φ,hφ,l⟩ := compact.tendsto_subseq a
  let b : Test := BoundedContinuousFunction.mkOfBound g 2 fun x y => by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hg.2 x,hg.2 y])
  exact ⟨b,φ,hφ,BoundedContinuousFunction.norm_le_of_nonempty.mpr hg.2,
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp l⟩

end C1
end SparseLaw.Slope.LogInsert
