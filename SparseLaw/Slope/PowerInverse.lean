module

public import SparseLaw.Slope.PowerSystem

@[expose] public section


/-! # The inverse of one operator at the higher powers

One operator on one test is a pair of equal operators with a zero second branch. -/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BoundedContinuousFunction
noncomputable section
namespace SparseLaw.Slope.LogInsert.Branch
variable {Ω : Type} [MeasurableSpace Ω] (P : Branch Ω)

section restrict
variable {μ : Measure Ω} (h : μ ≤ P.law)

/-- The same branch on a smaller measure. -/
def restrict : Branch Ω where
  __ := P
  law := μ
  finite := ⟨(h univ).trans_lt (measure_lt_top P.law _)⟩
  regular := (ae_mono h) P.regular

lemma restrict_powers {n : ℕ} {B : ℝ} (p : P.Powers n B) : (P.restrict h).Powers n B :=
  ⟨p.pos,fun j i => (ae_mono h) (p.jets j i)⟩

end restrict

/-- The pair of equal operators without a second branch. -/
def solo : Couple Ω := ⟨fun _ => P,fun _ => P.restrict (Measure.zero_le _)⟩

lemma solo_T (j : ℕ) (f : Bool → ℝ → ℝ) (h : Bool) (u : ℝ) : P.solo.T j f h u = P.T j (f h) u :=
  (congrArg (P.T j (f h) u+·) (integral_zero_measure _)).trans (add_zero _)

structure Margin (w : Test) (l δ : ℝ) : Prop where
  lp : 0 < l
  dp : 0 < δ
  lo : ∀ u, l ≤ w u
  loss : ∀ u, P.J w u ≤ w u-δ

def Solves (j : ℕ) (γ : ℝ) (f y : ℝ → ℝ) : Prop := ∀ u, f u-γ*P.T j f u = y u

variable {P} {B D l δ γ : ℝ} {w : Test} {j n : ℕ}

lemma Margin.solo (m : P.Margin w l δ) : P.solo.Margin w l δ :=
  ⟨m.lp,m.dp,m.lo,fun _ u => ((congrArg (P.J w u+·) (integral_zero_measure _)).trans (add_zero _)).trans_le (m.loss u)⟩

lemma Powers.solo (h : P.Powers n B) (d : P.mass ≤ D) : P.solo.Powers n B D :=
  ⟨fun _ => h,fun _ => P.restrict_powers (Measure.zero_le _) h,fun _ => (congrArg (P.mass+·) (measureReal_zero_apply univ)).trans_le ((add_zero _).trans_le d)⟩

lemma Solves.solo {f y : ℝ → ℝ} (e : P.Solves j γ f y) : P.solo.Solves j γ (fun _ => f) fun _ => y :=
  fun h u => by rw [solo_T]; exact e u

lemma Margin.unique (m : P.Margin w l δ) (p : 2 ≤ j) (g : γ ∈ Icc (0:ℝ) 1)
    (f k : Test) (e : ∀ u, f u-γ*P.T j f u = k u-γ*P.T j k u) : f = k :=
  congrFun (m.solo.unique (f := fun _ => f) (k := fun _ => k) p g (Solves.solo e) (Solves.solo fun _ => rfl)) true

theorem Powers.solve (h : P.Powers 1 B) (m : P.Margin w l δ) (d : P.mass ≤ D) (p : 2 ≤ j) (g : γ ∈ Icc (0:ℝ) 1) (y : C1) :
    ∃ f : C1, P.Solves j γ f.val y.val := by
  obtain ⟨k,e⟩ := (h.solo d).solve m.solo p g fun _ => y
  exact ⟨k true,fun u => by rw [← P.solo_T j (fun h => (k h).val) true]; exact e true u⟩

end SparseLaw.Slope.LogInsert.Branch
