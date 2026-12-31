module

public import SparseLaw.Slope.PoissonLogProb
public import SparseLaw.Tools.RectSlopes

@[expose] public section


/-! # Ordered divided differences and a diagonal product estimate

Keep the first argument of F at the final node in the leading term.
Every other term has at least one difference in that argument. -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Nodes
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S T : Set ℝ} {a x : ℝ} {xs : List ℝ}

def Valid : Set ℝ → List ℝ → ℝ → Prop
  | A, [], y => y ∈ A
  | A, z::zs, y => z ∈ A ∧ Valid (A \ {z}) zs y

lemma Valid.last (h : Valid S xs x) : x ∈ S := by
  induction xs generalizing S with
  | nil => exact h
  | cons z zs ih => exact (ih h.2).1

lemma Valid.mono (h : Valid S xs x) (b : S ⊆ T) : Valid T xs x := by
  induction xs generalizing S T with
  | nil => exact b h
  | cons z zs ih => exact ⟨b h.1,ih h.2 (sdiff_subset_sdiff b le_rfl)⟩

def dd : List ℝ → (ℝ → E) → ℝ → E
  | [], f => f
  | z::zs, f => dd zs (slope f z)

@[simp] lemma dd_nil (f : ℝ → E) : dd [] f = f := rfl
@[simp] lemma dd_cons (z : ℝ) (zs : List ℝ) (f : ℝ → E) :
    dd (z::zs) f = dd zs (slope f z) := rfl

lemma dd_congr (h : Valid S xs x) {f g : ℝ → E} (e : ∀ y ∈ S, f y = g y) :
    dd xs f x = dd xs g x := by
  induction xs generalizing S f g with
  | nil => exact e x h
  | cons z zs ih =>
    exact ih h.2 (fun y l => by simp only [slope_def_module,e y l.1,e z h.1])

lemma dd_add (xs : List ℝ) (f g : ℝ → E) :
    dd xs (fun y => f y + g y) = fun y => dd xs f y + dd xs g y := by
  induction xs generalizing f g with
  | nil => rfl
  | cons z zs ih =>
    rw [dd_cons,dd_cons,dd_cons,← ih]
    congr 1
    funext y
    simp only [slope_def_module]
    module

lemma dd_sub (xs : List ℝ) (f g : ℝ → E) :
    dd xs (fun y => f y - g y) = fun y => dd xs f y - dd xs g y := by
  induction xs generalizing f g with
  | nil => rfl
  | cons z zs ih =>
    rw [dd_cons,dd_cons,dd_cons,← ih]
    congr 1
    funext y
    simp only [slope_def_module]
    module

lemma dd_smul (xs : List ℝ) (c : ℝ) (f : ℝ → E) :
    dd xs (fun y => c • f y) = fun y => c • dd xs f y := by
  induction xs generalizing f with
  | nil => rfl
  | cons z zs ih =>
    rw [dd_cons,dd_cons,← ih]
    congr 1
    funext y
    simp only [slope_def_module]
    module

lemma dd_const (h : xs ≠ []) (v : E) : dd xs (fun _ => v) = fun _ => 0 := by
  induction xs generalizing v with
  | nil => contradiction
  | cons z zs ih =>
    rw [dd_cons,show slope (fun _ : ℝ => v) z = (fun _ => 0) by ext; simp [slope_def_module]]
    by_cases e : zs = []
    · rw [e]; rfl
    exact ih e _

lemma dd_map {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (xs : List ℝ) (f : ℝ → E) :
    dd xs (fun y => A (f y)) = fun y => A (dd xs f y) := by
  induction xs generalizing f with
  | nil => rfl
  | cons z zs ih =>
    rw [dd_cons,dd_cons,← ih]
    congr 1
    funext y
    simp only [slope_def_module,map_smul,map_sub]

lemma dd_deriv (h : Valid S xs x) {f g : ℝ → ℝ → ℝ} {u : ℝ}
    (d : ∀ y ∈ S, HasDerivWithinAt (fun t => f t y) (g u y) T u) :
    HasDerivWithinAt (fun t => dd xs (f t) x) (dd xs (g u) x) T u := by
  induction xs generalizing S f g with
  | nil => exact d x h
  | cons z zs ih =>
    refine ih h.2 (f := fun t => slope (f t) z) (g := fun t => slope (g t) z) ?_
    intro y l
    simp only [slope_def_module]
    exact ((d y l.1).sub (d z h.1)).const_smul (y-z)⁻¹

/-- No estimate is required for the term with all differences in the second slot. -/
theorem diagonal (h : Valid S xs x) (F : ℝ → ℝ → E) {C : ℝ}
    (b : ∀ ys zs : List ℝ, ys ≠ [] → ys.length+zs.length = xs.length →
      ∀ y z, Valid S ys y → Valid T zs z →
        ‖dd ys (fun t => dd zs (F t) z) y‖ ≤ C)
    (j : S ⊆ T) :
    ‖dd xs (fun y => F y y) x - dd xs (F x) x‖ ≤ xs.length * C := by
  induction xs generalizing S T F with
  | nil => simp
  | cons a xs ih =>
    let G := fun y => slope (F y) a
    let R := slope (fun y => F y a) a
    have e : slope (fun y => F y y) a = fun y => G y y + R y := by
      funext y
      simp only [G,R,slope_def_module]
      module
    have u : ‖dd xs R x‖ ≤ C := b (a::xs) [] (by simp) (by simp) x a h (j h.1)
    have v := ih (S := S \ {a}) (T := T \ {a}) h.2 G (by
      intro ys zs l r y z q d
      exact b ys (a::zs) l (by simp only [List.length_cons] at *; omega)
        y z (q.mono sdiff_subset) ⟨j h.1,d⟩) (sdiff_subset_sdiff j le_rfl)
    rw [dd_cons,e,dd_add,dd_cons,add_sub_right_comm,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add v u)

end SparseLaw.Slope.LogInsert.Nodes
