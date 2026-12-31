module

public import SparseLaw.Slope.CornerLipschitz

@[expose] public section


/-! # Choose the interval before the degree and both prices -/
open MeasureTheory Set Real
open scoped NNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner

theorem uniform_comparison (D : ℝ) :
    ∃ η > (0:ℝ), ∃ K > (0:ℝ), ∀ {d : ℝ≥0} (X Y : Trial d D),
      X.w ≤ η → Y.w ≤ η → |Y.ratio-X.ratio| ≤ K*|Y.w-X.w| ∧
        |Y.δ-X.δ| ≤ K*|Y.w-X.w| := by
  obtain ⟨J,j,a⟩ := Trial.uniform D 2
  obtain ⟨N,n,b⟩ := Trial.uniform D 4
  let M := max J N
  have m : 1 ≤ M := j.trans (le_max_left _ _)
  have p := zero_lt_one.trans_le m
  have l := zero_lt_one.trans_le (large_ge m)
  have k := zero_lt_one.trans_le (cost_ge m)
  let η := min ((1/128)/large M) ((1/2)/M)
  have o : 0 < η := by unfold η; positivity
  refine ⟨η,o,lip M,by unfold lip; positivity,?_⟩
  intro d X Y u v
  let T : Bool → Trial d D := fun i => if i then Y else X
  have e : z T ≤ η := max_le v u
  have w : z T*large M ≤ 1/128 :=
    (le_div_iff₀ l).mp (e.trans (min_le_left _ _))
  have h : z T ≤ 1 := by
    linarith only [w,le_mul_of_one_le_right (zp T).le (large_ge m)]
  have f (i : Bool) : moment (T i).V 2 ≤ M := (a (T i)).1.trans (le_max_left _ _)
  have r (i : Bool) : (T i).w ≤ z T := by
    cases i
    · exact le_max_right _ _
    · exact le_max_left _ _
  have g (i : Bool) := (T i).delta_bound (f i) ((le_div_iff₀ p).mp
    ((r i).trans (e.trans (min_le_right _ _))))
  have t : Bounds T M :=
    ⟨m,f,fun i => (b (T i)).1.trans (le_max_right _ _),fun i => (g i).2,
      fun i => (g i).1.trans (mul_le_mul_of_nonneg_left (r i) two_pos.le),h⟩
  obtain ⟨C⟩ := joint_exists T
  refine ⟨C.ratio_gap t w,?_⟩
  obtain ⟨c,d'⟩ := C.estimates t w
  have q : 8*cost M*(1+128*large M) ≤ lip M := by
    unfold lip
    have u := cost_ge m
    have y := large_ge m
    nlinarith only [mul_nonneg k.le (mul_nonneg k.le l.le),sq_nonneg (cost M),mul_nonneg k.le l.le,k.le]
  have v₁ := mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ 8*cost M)
  change B T ≤ lip M * Corner.h T
  linarith only [v₁,d',mul_le_mul_of_nonneg_right q (hp T)]

theorem uniform_ratio (D : ℝ) :
    ∃ η > (0:ℝ), ∃ K > (0:ℝ), ∀ {d : ℝ≥0} (X Y : Trial d D),
      X.w ≤ η → Y.w ≤ η → |Y.ratio-X.ratio| ≤ K*|Y.w-X.w| := by
  obtain ⟨η,p,K,k,h⟩ := uniform_comparison D
  exact ⟨η,p,K,k,fun X Y u v => (h X Y u v).1⟩

theorem uniform_delta (D : ℝ) :
    ∃ η > (0:ℝ), ∃ K > (0:ℝ), ∀ {d : ℝ≥0} (X Y : Trial d D),
      X.w ≤ η → Y.w ≤ η → |Y.δ-X.δ| ≤ K*|Y.w-X.w| := by
  obtain ⟨η,p,K,k,h⟩ := uniform_comparison D
  exact ⟨η,p,K,k,fun X Y u v => (h X Y u v).2⟩

end SparseLaw.Slope.Survival.Corner
