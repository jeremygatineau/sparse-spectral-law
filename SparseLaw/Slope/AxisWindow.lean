module

public import SparseLaw.Slope.AxisAffinity

@[expose] public section


/-! # One weighted and inverse window for the cubic and Poisson averages -/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Cubic
open Slightly PoissonLaw Survival

def Face (w : SegmentInput.Space) (Q : Skipped) : Prop :=
  ∃ (μ ν : Measure ℝ≥0∞) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
    (ρ : Measure UnitSeg) (_ : IsProbabilityMeasure ρ),
    (∀ᵐ x ∂(mark μ).law, 0 < x) ∧ (∀ᵐ x ∂(mark ν).law, 0 < x) ∧
    logLaw (mark μ) = w.2.1 ∧ logLaw (mark ν) = w.2.2 ∧
    Q = data (w.1.2-1) (chord μ ν (barycentre ρ))

def Nearby (w : SegmentInput.Space) (Q : Skipped) : Prop :=
  Face w Q ∨ ∃ S : SegmentInput, S.point = w ∧ Q = S.lists.average S.hb S.ρ

variable {x : ℝ} (p : 0 < x)
include p

theorem near_average {ε : ℝ} (r : 0 < ε) :
    letI := (fix_fixed p).prob
    ∀ᶠ w in 𝓝 (SegmentInput.centre p), ∀ Q, Nearby w Q →
      Q.Perturb (data (x-1) (fix (x-1))) ε := by
  let _ := (fix_fixed p).prob
  have m := weak_positive _ (mark_pos (fix_fixed p)) r
  have l : Tendsto (fun w : SegmentInput.Space => w.1.2-1)
      (𝓝 (SegmentInput.centre p)) (𝓝 (x-1)) :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.sub_const 1
  have t : Tendsto (fun w : SegmentInput.Space => w.2.1)
      (𝓝 (SegmentInput.centre p)) (𝓝 (logLaw (mark (fix (x-1))))) :=
    (continuous_fst.comp continuous_snd).continuousAt
  have v : Tendsto (fun w : SegmentInput.Space => w.2.2)
      (𝓝 (SegmentInput.centre p)) (𝓝 (logLaw (mark (fix (x-1))))) :=
    (continuous_snd.comp continuous_snd).continuousAt
  filter_upwards [SegmentInput.near_segments p r,t.eventually m,v.eventually m,
    (length_cont.continuousAt.tendsto.comp l).eventually
      (weak_positive _ (length_pos _) r)] with w h i j k Q g
  rcases g with ⟨μ,ν,_,_,ρ,_,a,b,c,d,rfl⟩ | ⟨S,e,rfl⟩
  · let u := barycentre ρ
    have z := exact_pairs (w.1.2-1) (chord μ ν u)
    refine ⟨r.le,Rel.refl r.le zero_le_one,Rel.refl r.le zero_le_one,
      mark (chord μ ν u),lengthLaw (w.1.2-1),mark (fix (x-1)),lengthLaw (x-1),
      ⟨z.marks,z.factors,?_⟩,exact_pairs _ _,?_,k _ (length_pos _) rfl⟩
    · intro K y f n o
      exact (z.error y f n o).trans (mul_le_mul_of_nonneg_left r.le y)
    rw [mark_chord]
    apply Close.segment (a := mark μ) (c := mark ν) (a.mono fun _ e => e.le)
      (b.mono fun _ e => e.le) (i _ a c) (j _ b d)
  exact h S e

theorem common_window :
    letI := (fix_fixed p).prob
    ∃ l r : ℝ, l ≤ r ∧ ∃ b > (0:ℝ), ∃ θ < (1:ℝ), ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧
      ∀ᶠ w in 𝓝 (SegmentInput.centre p), ∀ Q, Nearby w Q →
        Weighted (fix (x-1)) l r b θ Q ∧ Q.branch.Higher C ∧ Q.Dual C := by
  let _ := (fix_fixed p).prob
  obtain ⟨l,r,m,b,h,θ,t,ε,e,j⟩ := weighted_readings (fix_fixed p)
  obtain ⟨η,g,C,c,f⟩ := all_orders (fix_fixed p)
  refine ⟨l,r,m,b,h,θ,t,C,c,?_⟩
  filter_upwards [near_average p (show 0 < ε/5 by positivity),near_average p g] with w i k Q a
  have v := (i Q a).readings
  rw [mul_div_cancel₀ _ (by norm_num : (5:ℝ) ≠ 0)] at v
  exact ⟨j _ v,f _ (k _ a),Q.dual c (f _ (k _ a))⟩

end SparseLaw.Slope.LogInsert.Cubic
