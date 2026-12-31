module

public import SparseLaw.Slope.PoissonPartials

@[expose] public section


/-! # Distinct marked positions on the two lists

None varies the inward coordinate at speed 1/B. The chart B=1
applies uniformly at the critical face. At any positive price one
can take B larger than the ratio of the degree increment to price. -/
open Real
noncomputable section
namespace SparseLaw.Slope.LogInsert.Inward
open Chart
variable {I : Type} [DecidableEq I] {e B : ℝ}
abbrev State (I : Type) := ℝ × (I → ℝ)
def chart (I : Type) [DecidableEq I] (e B : ℝ) : Chart (State I) (Option I) where
  valid x := 0 < price e x.1 ∧ |e/B| ≤ price e x.1
  move i x t := match i with
    | none => (x.1+t/B,x.2)
    | some j => (x.1,fun k => x.2 k + if k = j then t else 0)
  base i x := by cases i <;> simp

def pile (d R : ℝ) (A : Finset I) (x : State I) := R + ∑ i ∈ A, exp (x.2 i)/d

lemma constant_jet {X J : Type} (D : Chart X J) (n : ℕ) {w : X → ℝ} {c : ℝ}
    (h : ∀ x, D.valid x → |c| ≤ w x) : D.Jet w n (fun _ => c) := by
  induction n generalizing c with
  | zero => exact ⟨h,fun _ _ _ => continuousAt_const⟩
  | succ n ih =>
    rw [Jet]
    exact ⟨h,fun _ => ⟨fun _ => 0,fun _ _ => hasDerivAt_const _ _,
      ih (fun x a => by rw [abs_zero]; exact (abs_nonneg _).trans (h x a))⟩⟩

lemma price_jet (n : ℕ) :
    (chart I e B).Jet (fun x => price e x.1) n (fun x => price e x.1) := by
  have v : ∀ x, (chart I e B).valid x → |price e x.1| ≤ price e x.1 :=
    fun _ h => (abs_of_pos h.1).le
  cases n with
  | zero => exact ⟨v,by
      intro i x _
      cases i <;> simp only [chart,price] <;> fun_prop⟩
  | succ n =>
    rw [Jet]
    refine ⟨v,fun i => ?_⟩
    cases i with
    | none =>
      refine ⟨fun _ => -(e/B),fun x _ => ?_,constant_jet _ _ (fun x h => by rw [abs_neg]; exact h.2)⟩
      simpa only [one_div,div_eq_mul_inv,price,chart,one_mul] using!
        ((((hasDerivAt_id' (0:ℝ)).div_const B).const_add x.1).const_mul e).const_sub 1
    | some i =>
      exact ⟨fun _ => 0,fun x _ => hasDerivAt_const (0:ℝ) (price e x.1),constant_jet _ _
        (fun x h => by rw [abs_zero]; exact h.1.le)⟩

variable {d R S : ℝ} {A C : Finset I}

omit [DecidableEq I] in
lemma pile_nn (h : 0 < d) (r : 0 ≤ R) (A : Finset I) (x : State I) : 0 ≤ pile d R A x := by
  unfold pile; positivity

lemma pile_move (A : Finset I) (j : I) (x : State I) (t : ℝ) :
    pile d R A ((chart I e B).move (some j) x t) =
      pile d R A x + if j ∈ A then (exp (x.2 j)/d)*(exp t-1) else 0 := by
  unfold pile
  simp only [chart]
  have a (i : I) : exp (x.2 i + if i = j then t else 0)/d =
      exp (x.2 i)/d + if i = j then exp (x.2 j)/d*(exp t-1) else 0 := by
    by_cases p : i = j
    · subst i; simp only [↓reduceIte,exp_add]; ring
    simp [p]
  simp_rw [a]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',← add_assoc]

lemma stable_jet {X J : Type} {D : Chart X J} {w f : X → ℝ}
    (b : ∀ x, D.valid x → |f x| ≤ w x)
    (h : ∀ i, D.Partial i f f ∨ D.Partial i f (fun _ => 0)) (n : ℕ) :
    D.Jet w n f := by
  induction n with
  | zero =>
    refine ⟨b,fun i x p => ?_⟩
    rcases h i with t|t <;> exact (t x p).continuousAt
  | succ n ih =>
    rw [Jet]
    refine ⟨b,fun i => ?_⟩
    rcases h i with a|a
    · exact ⟨_,a,ih⟩
    exact ⟨_,a,constant_jet _ _ (fun x p => by rw [abs_zero]; exact (abs_nonneg _).trans (b x p))⟩

theorem pile_jet (h : 0 < d) (r : 0 ≤ R) (A : Finset I) (n : ℕ) :
    (chart I e B).Jet (pile d R A) n (pile d R A) := by
  have v : ∀ x, (chart I e B).valid x → |pile d R A x| ≤ pile d R A x :=
    fun x _ => (abs_of_nonneg (pile_nn h r A x)).le
  cases n with
  | zero => exact ⟨v,by
      intro i x _
      cases i with
      | none => simp only [pile,chart]; exact continuousAt_const
      | some j => simp_rw [pile_move]; split <;> fun_prop⟩
  | succ n =>
    rw [Jet]
    have z := constant_jet (chart I e B) n (w := pile d R A) (c := 0)
      (fun x _ => by rw [abs_zero]; exact pile_nn h r A x)
    refine ⟨v,fun i => ?_⟩
    cases i with
    | none => exact ⟨_,fun x _ => hasDerivAt_const (0:ℝ) (pile d R A x),z⟩
    | some j =>
      by_cases a : j ∈ A
      · refine ⟨fun x => exp (x.2 j)/d,fun x _ => ?_,stable_jet ?_ ?_ _⟩
        · simp only [pile_move,a,↓reduceIte]
          simpa using (((hasDerivAt_exp (0:ℝ)).sub_const 1).const_mul
            (exp (x.2 j)/d)).const_add (pile d R A x)
        · intro x _
          rw [abs_of_pos (by positivity)]
          exact le_add_of_nonneg_of_le r (Finset.single_le_sum
            (f := fun i => exp (x.2 i)/d) (fun _ _ => by positivity) a)
        intro i
        cases i with
        | none => exact .inr (fun x _ => hasDerivAt_const (0:ℝ) (exp (x.2 j)/d))
        | some k =>
          by_cases b : j = k
          · left
            intro x _
            simpa [chart,b] using (((hasDerivAt_id' (0:ℝ)).const_add (x.2 j)).exp.div_const d)
          right
          intro x _
          simp only [chart,b,↓reduceIte,add_zero]
          exact hasDerivAt_const _ _
      refine ⟨_,fun x _ => ?_,z⟩
      simp only [pile_move,a,↓reduceIte,add_zero]
      exact hasDerivAt_const _ _

end SparseLaw.Slope.LogInsert.Inward
