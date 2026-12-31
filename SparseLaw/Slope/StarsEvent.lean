module

public import SparseLaw.Slope.StarsLaw

@[expose] public section


/-! # Identifying the two rows on the common event -/

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace SparseLaw.Slope.Stars
open Flow Stationary.Tree

variable {d : ℝ≥0} {q t v : ℝ} {f : Env → ℝ}

private lemma incoming_eqn (S : Solution d q v f) :
    ∀ᵐ w ∂roots d, f (w.2.2 0) = full d q v f (unpack (w.2.2 0)) := by
  have P : MeasurePreserving (fun w : Star => w.2.2 0) (roots d) (poisson d) :=
    (show MeasurePreserving (fun z : ℕ → Env => z 0) (lists d) (poisson d) from
      ⟨measurable_pi_apply 0, infinitePi_eval _ 0⟩).comp
        (measurePreserving_snd.comp measurePreserving_snd)
  filter_upwards [P.quasiMeasurePreserving.ae
    ((unpack_preserving d).quasiMeasurePreserving.ae S.eqn)] with w hw
  simpa only [pack_unpack] using hw

lemma point_row (S : Solution d q v f) :
    ∀ᵐ w ∂roots d, w.1.1 = 2 → w.2.1 = 1 →
      point d q v f w = row d q v (incoming d v (f (w.2.2 0))) (f (w.1.2 0)) (f (w.1.2 1)) := by
  filter_upwards [S.cavity] with w hw a b
  rw [point, (hw 0 (by simp [a])).2]
  simp only [row, diag, full, input, a, b, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, incoming]
  congr 1
  rw [div_mul_eq_mul_div, div_div, mul_comm _ (d : ℝ)]

private lemma both_rows (S : Solution d q v f) (G : Set Env) :
    ∀ᵐ w ∂roots d, w ∈ event G →
      point d q v f (skipIn w) =
        shortRow d q v (f (child (w.2.2 0))) (f (w.1.2 0)) (f (w.1.2 1)) ∧
      point d q v f w =
        longRow d q v (f (child (w.2.2 0))) (f (w.1.2 0)) (f (w.1.2 1)) := by
  filter_upwards [point_row S, (skipIn_preserving d).quasiMeasurePreserving.ae (point_row S),
    incoming_eqn S] with w A B E hw
  obtain ⟨a,b,⟨⟨c,e,_⟩,_⟩,_⟩ := hw
  refine ⟨B a b, ?_⟩
  rw [A a b, E]
  simp only [longRow, extended, incoming, full, input, c, e, Finset.sum_range_one,
    Finset.sum_range_zero, zero_div, add_zero, child]
  rw [div_div, mul_comm _ (d : ℝ)]

/-- On the common event both price comparisons use the same three environments. -/
theorem event_compare (hd : 0 < (d : ℝ)) (hq : 0 < q) (ht : 0 < t) (hv : 0 < v)
    (h R : ℝ) :
    let D := comparison d q t v (stationary d q v) (stationary d t v)
    ∀ᵐ w ∂roots d, w ∈ event (good d q t v h R) →
      ∃ x y z X Y Z : ℝ, x ∈ Set.Icc h R ∧ y ∈ Set.Icc h R ∧ z ∈ Set.Icc h R ∧
        X ∈ Set.Icc 0 R ∧ Y ∈ Set.Icc 0 R ∧ Z ∈ Set.Icc 0 R ∧
        Inside (shortRow d q v x y z) ∧ Inside (longRow d q v x y z) ∧
        Inside (shortRow d t v X Y Z) ∧ Inside (longRow d t v X Y Z) ∧
        priceCost d q t v x y z X Y Z ≤ D (skipIn w) + D w := by
  let G := good d q t v h R
  have S := stationary_solution hd hq hv
  have T := stationary_solution hd ht hv
  have C := comparison_lower S T hv
  filter_upwards [both_rows S G, both_rows T G, C,
    (skipIn_preserving d).quasiMeasurePreserving.ae C] with w A B L K hw
  obtain ⟨a,b⟩ := A hw
  obtain ⟨c,e⟩ := B hw
  have short := K.2 hw.1
  have long := L.2 hw.1
  rw [a,c] at short
  rw [b,e] at long
  obtain ⟨_,_,⟨⟨_,_,hx⟩,hy⟩,_,hz⟩ := hw
  exact ⟨_,_,_,_,_,_,hx.1,hy.1,hz.1,hx.2,hy.2,hz.2,
    short.1,long.1,short.2.1,long.2.1,add_le_add short.2.2 long.2.2⟩

end SparseLaw.Slope.Stars
