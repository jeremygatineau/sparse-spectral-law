module

public import SparseLaw.Slope.TaylorLawTop
public import SparseLaw.Slope.MixedTranslation

@[expose] public section


/-! # The actual segment average on an arbitrary completed direction

The residual kernel identity gives the result first on each point.
A common transport norm passes both measurability and the integral
identity to the closed linear span. -/
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Lists
open Weak PoissonLaw
variable (L : Lists) {b : RealLaw} (p : ∀ᵐ x ∂b.law, 0 < x)
  (ρ : Measure UnitSeg) [IsProbabilityMeasure ρ] {n : ℕ}

lemma transport_cost (n : ℕ) (u : UnitSeg) :
    ((L.atPoint p u).data.transport n).M = (L.data.transport n).M := by
  have e (Q : Lists) : Q.data.branch.mass = Q.total + Q.total := by
    change (Q.data.both univ).toReal = _
    rw [Skipped.both,add_apply,Measure.map_apply (Skipped.mt _) MeasurableSet.univ,
      Measure.map_apply (Skipped.mt _) MeasurableSet.univ,preimage_univ,preimage_univ,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact congrArg₂ (· + ·) Q.data_mass Q.data_mass
  unfold Skipped.transport Branch.Powers.acts
  simp only [e]
  rfl

def sampled (f : UnitTest n) (σ : Law n) (u : UnitSeg) :=
  eval f (((L.atPoint p u).data.transport n).adjoint σ)

def Averaged (f : UnitTest n) (σ : Law n) :=
  Integrable (L.sampled p f σ) ρ ∧
    eval f (((L.average p ρ).transport n).adjoint σ) = ∫ u, L.sampled p f σ u ∂ρ

lemma sampled_bound (f : UnitTest n) (σ : Law n) (u : UnitSeg) :
    ‖L.sampled p f σ u‖ ≤ (L.data.transport n).M * ‖σ‖ := by
  rw [← L.transport_cost p n u]
  exact (eval_norm _ _).trans (Branch.Acts.estimate _ _)

lemma averaged_point (f : UnitTest n) (x : ℝ) : L.Averaged p ρ f (point n x) := by
  let F := (L.average p ρ).centred f.k.val x
  have e : L.sampled p f (point n x) = fun u => ∫ z, F z ∂(L.atPoint p u).data.μ := by
    funext u
    rw [sampled,Branch.Acts.single,Branch.eval_turn]
    exact ((L.atPoint p u).data.insertion f.k x).2
  have i : Integrable F ((L.kernel p ∘ₖ Kernel.const Unit ρ) ()) :=
    ((L.average p ρ).insertion f.k x).1
  rw [Averaged,e,Branch.Acts.single,Branch.eval_turn,((L.average p ρ).insertion f.k x).2]
  exact ⟨i.integral_comp,L.integrate p ρ i⟩

theorem average_adjoint (f : UnitTest n) (σ : Law n) : L.Averaged p ρ f σ := by
  refine point_induction (L.Averaged p ρ f) ?_ (L.averaged_point p ρ f) ?_ ?_ ?_ σ
  · apply isSeqClosed_iff_isClosed.mp
    intro v τ h t
    have e (j : ℕ) : L.Averaged p ρ f (v j) := h j
    have c (u : UnitSeg) : Continuous (fun w => L.sampled p f w u) :=
      (eval f).continuous.comp ((L.atPoint p u).data.transport n).adjoint.continuous
    have a (u : UnitSeg) : Tendsto (fun j => L.sampled p f (v j) u) atTop
        (𝓝 (L.sampled p f τ u)) := (c u).continuousAt.tendsto.comp t
    obtain ⟨B,b⟩ := t.norm.bddAbove_range
    have y (j : ℕ) := (e j).1.aestronglyMeasurable
    have m : AEStronglyMeasurable (L.sampled p f τ) ρ :=
      aestronglyMeasurable_of_tendsto_ae atTop y (.of_forall a)
    refine ⟨.of_bound m _ (.of_forall (L.sampled_bound p f τ)),?_⟩
    have w := tendsto_integral_filter_of_dominated_convergence (fun _ => (L.data.transport n).M*B)
      (.of_forall y) (.of_forall fun j => .of_forall fun u =>
        (L.sampled_bound p f (v j) u).trans (mul_le_mul_of_nonneg_left (b (mem_range_self j))
          (L.data.transport n).pos.le)) (integrable_const _) (.of_forall a)
    have z := ((eval f).continuous.comp ((L.average p ρ).transport n).adjoint.continuous).continuousAt
      (x := τ) |>.tendsto.comp t
    exact tendsto_nhds_unique (z.congr (fun j => (e j).2)) w
  · have e : L.sampled p f 0 = 0 := by funext u; simp [sampled]
    simp [Averaged,e]
  · intro u v a b
    have e : L.sampled p f (u+v) = L.sampled p f u + L.sampled p f v := by
      funext t; simp [sampled]
    rw [Averaged,e,map_add,map_add,a.2,b.2,integral_add' a.1 b.1]
    exact ⟨a.1.add b.1,rfl⟩
  · intro c u a
    have e : L.sampled p f (c • u) = c • L.sampled p f u := by funext t; simp [sampled]
    rw [Averaged,e,map_smul,map_smul,a.2]
    exact ⟨a.1.smul c,(integral_smul _ _).symm⟩

end SparseLaw.Slope.LogInsert.Lists
