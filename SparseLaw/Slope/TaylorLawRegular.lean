module

public import SparseLaw.Slope.TaylorLawInduction
public import SparseLaw.Tools.RectDerivative

@[expose] public section


/-! # Recovering actual derivatives from bounded anchored differences -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Nodes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S T : Set ℝ} {k : ℕ} {C : ℝ} {f : ℝ → E}

def Bounded (C : ℝ) (k : ℕ) (S : Set ℝ) (f : ℝ → E) :=
  ∀ xs : List ℝ, ∀ x, xs.length ≤ k → Valid S xs x → ‖dd xs f x‖ ≤ C

lemma zero_rect (p : 0 ≤ C) (k : ℕ) (S T : Set ℝ) :
    RectSlopes C k S T (fun _ _ => (0:E)) := by
  induction k generalizing S T with
  | zero => exact fun _ _ _ _ => (norm_zero.trans_le p)
  | succ k ih =>
    refine ⟨fun _ _ _ _ => norm_zero.trans_le p,fun a _ => ?_,fun b _ => ?_⟩
    · exact (ih _ _).cong fun _ _ _ _ => by simp [slope_def_module]
    exact (ih _ _).cong fun _ _ _ _ => by simp [slope_def_module]

lemma Bounded.rect (h : Bounded C k S f) (p : 0 ≤ C) :
    RectSlopes C k S univ (fun x _ => f x) := by
  induction k generalizing S f with
  | zero => exact fun x z _ _ => h [] x le_rfl z
  | succ k ih =>
    refine ⟨fun x z _ _ => h [] x (Nat.zero_le _) z,fun a b => ?_,fun y _ => ?_⟩
    · exact ih (f := slope f a) (fun xs x l v => h (a::xs) x (by simpa using l) ⟨b,v⟩)
    exact (zero_rect (E := E) p _ _ _).cong fun _ _ _ _ => by simp [slope_def_module]

def derivativeCost : ℕ → ℝ
  | 0 => 1
  | k+1 => derivativeCost k * (k+2:ℝ)

lemma derivativeCost_eq (k : ℕ) : derivativeCost k = ((k+1).factorial : ℝ) := by
  induction k with
  | zero => simp [derivativeCost]
  | succ k ih => rw [derivativeCost,ih,Nat.factorial_succ (k+1)]; push_cast; ring

lemma derivativeCost_pos (k : ℕ) : 0 < derivativeCost k := by
  rw [derivativeCost_eq]
  positivity

variable [CompleteSpace E]

lemma regular (h : RectSlopes C (k+1) S univ (fun x _ => f x)) (p : 0 ≤ C)
    (a : IsOpen S) :
    ContDiffOn ℝ k f S ∧ ∀ x ∈ S, ‖iteratedDeriv k f x‖ ≤ derivativeCost k*C := by
  obtain ⟨s,b⟩ := RectSlopes.smooth_curve a.uniqueDiffOn (mem_univ 0) p h
  refine ⟨s,fun x l => ?_⟩
  rw [derivativeCost_eq,← iteratedDerivWithin_of_isOpen a l]
  exact b k le_rfl x l

theorem Bounded.smooth (h : Bounded C (k+1) S f) (p : 0 ≤ C) (a : IsOpen S) :
    ContDiffOn ℝ k f S ∧ ∀ x ∈ S, ‖iteratedDeriv k f x‖ ≤ derivativeCost k*C :=
  regular (h.rect p) p a

end SparseLaw.Slope.LogInsert.Nodes
