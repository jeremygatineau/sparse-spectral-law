module

public import SparseLaw.Slope.PoissonNeighbourhood

@[expose] public section


/-! # The supercritical inverse and its application to selected laws -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Stationary Stationary.Tree LogInsert

variable {d : ℝ≥0} (hd : 1 < (d:ℝ)) (q : Price)

lemma selected_fixed :
    let L := (path hd q q).lists
    Fixed L.d L.q 0 L.withZero.law := by
  let L := (path hd q q).lists
  have e : L.withZero.law = (law hd q).law := (live_spec hd q).law.symm
  change Fixed d q 0 L.withZero.law
  rw [e]
  exact (spec hd q).1.1

theorem supercritical_inverse :
    ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧
      ∀ᶠ w in 𝓝 (((d:ℝ),(q:ℝ)),logLaw (liveLaw hd q),logLaw (liveLaw hd q)),
        ∀ (R : Lists) (y : RealLaw) (j : ∀ᵐ x ∂y.law, 0 < x), R.location y = w →
          R.data.branch.Higher C ∧ R.data.Dual C ∧
          ∀ (ρ : Measure UnitSeg) [IsProbabilityMeasure ρ],
            (R.average j ρ).branch.Higher C ∧ (R.average j ρ).Dual C :=
  Lists.neighbourhood (L := (path hd q q).lists) (selected_fixed hd q)

theorem supercritical_comparison :
    ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧
      ∀ᶠ w in 𝓝 (((d:ℝ),(q:ℝ)),logLaw (liveLaw hd q),logLaw (liveLaw hd q)),
        ∀ {D : ℝ≥0} (p : 1 < (D:ℝ)) (a b : Price),
          (((D:ℝ),(b:ℝ)),logLaw (liveLaw p a),logLaw (liveLaw p b)) = w →
          ∀ n, ‖Segment.centredLaw n (liveLaw p b)-Segment.centredLaw n (liveLaw p a)‖ ≤
            C n*(|log (b:ℝ)-log a|/(1-(path p a b).lists.r)) := by
  obtain ⟨C,h,t⟩ := supercritical_inverse hd q
  refine ⟨C,h,?_⟩
  filter_upwards [t] with w k D p a b e n
  let S := path p a b
  have j := (k S.lists S.b S.hb e).2.2 S.ρ
  exact stationary_bound p a b h j.1 n

end SparseLaw.Slope.Survival
