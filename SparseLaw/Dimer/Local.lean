module

public import TGWords
public import NeighborhoodUnique
public import SparseLaw.Dimer.Ratio
public import SparseLaw.Dimer.Band
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # The monomer-dimer model on a graph that is locally a tree

If the neighborhood of a vertex i in the directed graph ω is the tree τ up to depth m, the messages at the
vertices of this neighborhood lie between the bounds `band` computed on τ (`message_mem`). Hence the
probability that i is matched to its partner lies between the two bounds at the root (`diag_mem`). Nothing
is assumed about the graph outside the neighborhood.

A vertex of the tree has a near copy, joined to its parent, and a far copy. The near copy is a row or a
column, according to `active`. The proof is an induction from the boundary to the root. The rows and columns
that have been removed belong to ancestors of the present vertex. -/
open Finset SpectralEdge SpectralEdge.TreeSpace SpectralEdge.Neighborhood SpectralEdge.TreeGreen
noncomputable section
namespace SparseLaw.Dimer

variable {n m : ℕ} {r η : ℝ} {ω : Bernoulli.Ω n} {τ : TreeSpace.Ω} {i : Fin n} {l : Word → Fin n}

/-- The adjacency matrix, transposed if a is true. -/
def adj (ω : Bernoulli.Ω n) (a : Bool) (x y : Fin n) : ℝ :=
    if ω (if a then (y,x) else (x,y)) = true then 1 else 0

lemma adj_nonneg (ω : Bernoulli.Ω n) (a : Bool) (x y : Fin n) : 0 ≤ adj ω a x y := by
  unfold adj; split_ifs <;> norm_num

lemma adj_swap (ω : Bernoulli.Ω n) (a : Bool) : (fun x y => adj ω a y x) = adj ω !a := by
  funext x y; cases a <;> simp [adj]

/-- A sum over the neighbors is a sum over the children. -/
private lemma sum_children {N : ℕ} {S : Finset (Fin n)} {g : ℕ → Fin n} {e f : Fin n → ℝ} {p : Fin n → Prop}
    [DecidablePred p]
    (he : ∀ x ∈ S, e x = if p x then 1 else 0) (inj : Set.InjOn g (range N))
    (h : ∀ x, (x ∈ S ∧ p x) ↔ ∃ j < N, g j = x) : ∑ x ∈ S, e x * f x = ∑ j ∈ range N, f (g j) := by
  rw [← sum_image (f := f) inj, show (range N).image g = S.filter p by ext x; simp [h], sum_filter]
  exact sum_congr rfl fun x hx => by rw [he x hx]; split_ifs <;> simp

/-- The labels of the proper ancestors of w. -/
def Above (l : Word → Fin n) (w : Word) (x : Fin n) : Prop := ∃ v b, w = v ++ b ∧ b ≠ [] ∧ l v = x

/-- The rows R and columns C that are present when the message leaves the near copy of w: only copies of
ancestors are missing, and the copy of the parent that is joined to w is missing. -/
structure Present (l : Word → Fin n) (w : Word) (R C : Finset (Fin n)) : Prop where
  rows : ∀ x, x ∉ R → Above l w x
  cols : ∀ x, x ∉ C → Above l w x
  parent : ∀ u a, w = u ++ [a] → l u ∉ C

lemma prefix_mem {v b : Word} (h : v ++ b ∈ ball τ m) : v ∈ ball τ m := by
  induction b using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton b a ih => exact ih (parent_mem (by rwa [← List.append_assoc] at h))

/-- An ancestor of w is different from w and from its children. -/
lemma not_above (h : Match m i ω τ l) {w b : Word} (hw : w ++ b ∈ ball τ (m+1)) : ¬ Above l w
    (l (w ++ b)) := by
  rintro ⟨v, c, rfl, hc, e⟩
  rw [List.append_assoc] at hw e
  have := h.inj (prefix_mem hw) hw e
  simp [hc] at this

lemma ball_succ {w : Word} (h : w ∈ ball τ m) : w ∈ ball τ (m+1) := ball_mono τ (Nat.le_succ m) h

/-- The sums at w over the graph equal the sums over the children. -/
private lemma sums_eq (h : Match m i ω τ l) {w : Word} (hw : w ∈ ball τ m) {R C : Finset (Fin n)}
    (P : Present l w R C) :
    adj ω (active w) (l w) (l w) = 0 ∧
    near (adj ω (active w)) r η R C (l w) = η + ∑ j ∈ range (τ (w,false)),
      ratio (adj ω !(active w)) r η C (R.erase (l w)) (l (w ++ [(false,j)])) ∧
    far (adj ω (active w)) r η R C (l w) = η + ∑ j ∈ range (τ (w,true)),
      ratio (adj ω (active w)) r η (R.erase (l w)) (C.erase (l w)) (l (w ++ [(true,j)])) := by
  have w' := ball_succ hw
  have child {b j} (hj : j < τ (w,b)) : w ++ [(b,j)] ∈ ball τ (m+1) := mem_snoc.2 ⟨hw, hj⟩
  have ne {b j} (hj : j < τ (w,b)) : l (w ++ [(b,j)]) ≠ l w := fun e => by simpa using h.inj (child hj) w' e
  have inj (b) : Set.InjOn (fun j => l (w ++ [(b,j)])) (range (τ (w,b))) := fun j hj k hk e => by
    simpa using h.inj (child (mem_range.1 hj)) (child (mem_range.1 hk)) e
  have up {u a} (e : w = u ++ [a]) : l u ≠ l w := fun c => by
    have := h.inj (prefix_mem (e ▸ w')) w' c
    simp [e] at this
  refine ⟨?_, ?_, ?_⟩
  · have : ¬ ω (arc w false (l w) (l w)) = true := by
      rw [h.neighbors w hw]
      rintro (⟨-, u, a, e, c⟩ | ⟨j, hj, c⟩)
      · exact up e c
      · exact ne hj c
    cases a : active w <;> simpa [adj, arc, a] using this
  · rw [near, adj_swap]
    refine congrArg _ (sum_children (p := fun x => ω (arc w false (l w) x) =
        true) (fun x _ => ?_) (inj false) fun x => ?_)
    · cases a : active w <;> simp [adj, arc, a]
    · rw [h.neighbors w hw]
      constructor
      · rintro ⟨hx, ⟨-, u, a, e, rfl⟩ | c⟩
        · exact absurd (mem_of_mem_erase hx) (P.parent u a e)
        · exact c
      · rintro ⟨j, hj, rfl⟩
        exact ⟨mem_erase.2 ⟨ne hj, by_contra fun c => not_above h (child hj) (P.cols _ c)⟩, .inr ⟨j, hj, rfl⟩⟩
  · rw [far]
    refine congrArg _ (sum_children (p := fun x => ω (arc w true (l w) x) =
        true) (fun x _ => ?_) (inj true) fun x => ?_)
    · cases a : active w <;> simp [adj, arc, a]
    · rw [h.neighbors w hw]
      constructor
      · rintro ⟨hx, ⟨c, -⟩ | c⟩
        · cases c
        · exact c
      · rintro ⟨j, hj, rfl⟩
        exact ⟨mem_erase.2 ⟨ne hj, by_contra fun c => not_above h (child hj) (P.rows _ c)⟩, .inr ⟨j, hj, rfl⟩⟩

lemma Above.child {w : Word} {a : Letter} {x : Fin n} (h : Above l w x) : Above l (w ++ [a]) x := by
  obtain ⟨v, b, rfl, -, e⟩ := h
  exact ⟨v, b ++ [a], by simp, by simp, e⟩

private lemma above_self (w : Word) (a : Letter) : Above l (w ++ [a]) (l w) := ⟨w, [a], rfl, by simp, rfl⟩

private lemma missing {S : Finset (Fin n)} {w : Word} {a : Letter} (h : ∀ x, x ∉ S → Above l w x) (x)
    (hx : x ∉ S.erase (l w)) : Above l (w ++ [a]) x := by
  by_cases e : x = l w
  · exact e ▸ above_self w a
  · exact (h x fun c => hx (mem_erase.2 ⟨e, c⟩)).child

/-- **The messages in the graph lie between the bounds on the tree**, k levels above the boundary. -/
theorem message_mem (hr : 0 < r) (he : 0 < η) (h : Match m i ω τ l) (k : ℕ) {w : Word}
    (hk : w.length + k = m + 1)
    (hw : w ∈ ball τ (m+1)) {R C : Finset (Fin n)} (P : Present l w R C) :
    band r η k false (subtree τ w) ≤ ratio (adj ω (active w)) r η R C (l w) ∧
      ratio (adj ω (active w)) r η R C (l w) ≤ band r η k true (subtree τ w) := by
  induction k generalizing w R C with
  | zero => exact ⟨(ratio_pos (adj_nonneg ω _) he).le, by simpa [band] using ratio_le (adj_nonneg ω _) he⟩
  | succ k ih =>
    have hw' : w ∈ ball τ m := earlier hw (by omega)
    have here : ¬ Above l w (l w) := by simpa using not_above h (b := []) (by simpa using hw)
    obtain ⟨loop, U, V⟩ := sums_eq (r := r) (η := η) h hw' P
    have a := adj_nonneg ω (active w)
    rw [ratio_eq a he (by_contra fun c => here (P.rows _ c)) (by_contra fun c => here (P.cols _ c)) loop]
    have nU {j} (hj : j ∈ range (τ (w,false))) := ih (w := w ++ [(false,j)]) (by simp; omega)
      (mem_snoc.2 ⟨hw', mem_range.1 hj⟩) (R := C) (C := R.erase (l w))
      ⟨fun x hx => (P.cols x hx).child, missing P.rows, fun u a e => by
        rw [(snoc_eq.1 e).1]; exact notMem_erase _ _⟩
    have nV {j} (hj : j ∈ range (τ (w,true))) := ih (w := w ++ [(true,j)]) (by simp; omega)
      (mem_snoc.2 ⟨hw', mem_range.1 hj⟩) (R := R.erase (l w)) (C := C.erase (l w))
      ⟨missing P.rows, missing P.cols, fun u a e => by
        rw [(snoc_eq.1 e).1]; exact notMem_erase _ _⟩
    simp only [active_snoc, ite_true, Bool.false_eq_true, ite_false] at nU nV
    have s (s b) : branchSum η (band r η k s) b (subtree τ w) =
        η + ∑ j ∈ range (τ (w,b)), band r η k s (subtree τ (w ++ [(b,j)])) := by
      simp only [branchSum, count_subtree, branch_subtree]
    have hU := near_pos (r := r) (R := R) (C := C) (i := l w) a he
    have hV := far_pos (r := r) (R := R) (C := C) (i := l w) a he
    constructor
    · refine msg_mono hr hU (sum_pos hr he k _ _) ?_ ?_
      · rw [U, s]; exact add_le_add le_rfl (sum_le_sum fun j hj => (nU hj).2)
      · rw [V, s]; exact add_le_add le_rfl (sum_le_sum fun j hj => (nV hj).1)
    · refine msg_mono hr (sum_pos hr he k _ _) hV ?_ ?_
      · rw [U, s]; exact add_le_add le_rfl (sum_le_sum fun j hj => (nU hj).1)
      · rw [V, s]; exact add_le_add le_rfl (sum_le_sum fun j hj => (nV hj).2)

/-- The probability of the pair decreases in both sums. -/
private lemma pair_mono {U V U' V' : ℝ} (hr : 0 < r) (hU : 0 < U) (hV : 0 < V) (u : U ≤ U') (v : V ≤ V') :
    Star.pair r U' V' ≤ Star.pair r U V := by
  have : U*V ≤ U'*V' := mul_le_mul u v hV.le (hU.le.trans u)
  exact div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) (by linarith)

/-- **The probability that i is matched to its partner lies between the bounds at the root of the tree.** -/
theorem diag_mem (hr : 0 < r) (he : 0 < η) (h : Match m i ω τ l) :
    pairBound r η m false τ ≤ diag (adj ω false) (r^2) η i ∧ diag (adj ω false) (r^2) η i ≤
        pairBound r η m true τ := by
  have P : Present l [] (univ : Finset (Fin n)) univ :=
    ⟨fun x hx => absurd (mem_univ x) hx, fun x hx => absurd (mem_univ x) hx, fun u a e => by simp at e⟩
  obtain ⟨loop, U, V⟩ := sums_eq (r := r) (η := η) h (nil_mem τ m) P
  rw [h.root, active_nil] at loop U V
  have a := adj_nonneg ω false
  rw [diag_eq a he loop]
  have nU {j} (hj : j ∈ range (τ ([],false))) :=
      message_mem hr he h m (w := [] ++ [(false,j)]) (by simp; omega)
    (mem_snoc.2 ⟨nil_mem τ m, mem_range.1 hj⟩) (R := univ) (C := univ.erase i)
    ⟨fun x hx => absurd (mem_univ x) hx, fun x hx => missing (w := []) P.rows x (by rwa [h.root]),
        fun u a e => by
      rw [← (snoc_eq.1 e).1, h.root]; exact notMem_erase _ _⟩
  have nV {j} (hj : j ∈ range (τ ([],true))) := message_mem hr he h m (w := [] ++ [(true,j)]) (by simp; omega)
    (mem_snoc.2 ⟨nil_mem τ m, mem_range.1 hj⟩) (R := univ.erase i) (C := univ.erase i)
    ⟨fun x hx => missing (w := []) P.rows x (by rwa [h.root]),
        fun x hx => missing (w := []) P.rows x (by rwa [h.root]),
      fun u a e => by rw [← (snoc_eq.1 e).1, h.root]; exact notMem_erase _ _⟩
  simp only [active_snoc, active_nil, ite_true, Bool.false_eq_true, ite_false] at nU nV
  have s (s b) : branchSum η (band r η m s) b τ =
      η + ∑ j ∈ range (τ ([],b)), band r η m s (subtree τ ([] ++ [(b,j)])) := by
    simp only [branchSum, count, ← branch_subtree, subtree_nil]
  constructor
  · refine pair_mono hr (near_pos a he) (far_pos a he) ?_ ?_
    · rw [U, s]; exact add_le_add le_rfl (sum_le_sum fun j hj => (nU hj).2)
    · rw [V, s]; exact add_le_add le_rfl (sum_le_sum fun j hj => (nV hj).2)
  · refine pair_mono hr (sum_pos hr he m _ _) (sum_pos hr he m _ _) ?_ ?_
    · rw [U, s]; exact add_le_add le_rfl (sum_le_sum fun j hj => (nU hj).1)
    · rw [V, s]; exact add_le_add le_rfl (sum_le_sum fun j hj => (nV hj).1)

end SparseLaw.Dimer
