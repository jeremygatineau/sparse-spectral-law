module

public import Star
public import SparseLaw.Dimer.Bound

@[expose] public section


/-! # The recursion for ratios of monomer-dimer sums

For a row i the ratio `ratio A R C i` = Z(R - i, C)/(η Z(R, C)) is the message of row i in the graph with
rows R and columns C. Row i is unmatched, matched to its partner, the column i, or matched to another
column. The ratio is V/(r² + A i i + U V), where

* U is η plus the messages of the other columns j with A i j = 1 in the graph without row i,
* V is η plus the messages of the rows k with A k i = 1 in the graph without row i and column i

(`ratio_loop`). The probability `diag i` that i is matched to its partner along the pair of weight r² is
r²/(r² + A i i + U V) (`diag_loop`). Without a loop at i these are the message `Star.msg` and the
probability `Star.pair` of the recursion on the tree (`ratio_eq`, `diag_eq`). -/
open Finset
noncomputable section
namespace SparseLaw.Dimer
open SpectralEdge

variable {α : Type} [DecidableEq α] {A : α → α → ℝ} {r η : ℝ} {R C : Finset α} {i : α}

/-- The message of row i, for the pair weight r². -/
def ratio (A : α → α → ℝ) (r η : ℝ) (R C : Finset α) (i : α) : ℝ :=
  Z (pairs A (r^2) η) (R.erase i) C / (η * Z (pairs A (r^2) η) R C)

lemma pairs_swap (A : α → α → ℝ) (q η : ℝ) : (fun i j => pairs A q η j i) = pairs (fun i j => A j i) q η := by
  funext i j; simp only [pairs, eq_comm]

/-- η plus the messages of the columns joined to row i. -/
def near (A : α → α → ℝ) (r η : ℝ) (R C : Finset α) (i : α) : ℝ :=
  η + ∑ j ∈ C.erase i, A i j * ratio (fun i j => A j i) r η C (R.erase i) j

/-- η plus the messages of the rows joined to column i. -/
def far (A : α → α → ℝ) (r η : ℝ) (R C : Finset α) (i : α) : ℝ :=
  η + ∑ k ∈ R.erase i, A k i * ratio A r η (R.erase i) (C.erase i) k

section
variable (hA : ∀ i j, 0 ≤ A i j) (he : 0 < η)
include hA he

lemma ratio_pos : 0 < ratio A r η R C i :=
  div_pos (pos (pairs_nonneg hA (sq_nonneg r))) (mul_pos he (pos (pairs_nonneg hA (sq_nonneg r))))

/-- Fewer rows have fewer matchings, so a message is at most 1/η. -/
lemma ratio_le : ratio A r η R C i ≤ 1/η := by
  have hu := pairs_nonneg (η := η) hA (sq_nonneg r)
  rw [ratio, div_le_div_iff₀ (mul_pos he (pos hu)) he, one_mul, mul_comm η]
  refine mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (fun M hM => ?_)
    fun M _ _ => weight_nonneg hu M) he.le
  obtain ⟨s, m⟩ := mem_matchings.1 hM
  exact mem_matchings.2 ⟨s.trans (product_subset_product_left (erase_subset _ _)), m⟩

/-- The column i in the graph without row i. -/
private lemma far_eq (hC : i ∈ C) :
    far A r η R C i * Z (pairs A (r^2) η) (R.erase i) (C.erase i) =
      η * Z (pairs A (r^2) η) (R.erase i) C := by
  set u := pairs A (r^2) η with hu
  have z (R C) : Z u R C ≠ 0 := (pos (pairs_nonneg hA (sq_nonneg r))).ne'
  rw [expand_col hC, far, add_mul, sum_mul, mul_add, mul_sum]
  refine congrArg₂ _ rfl (sum_congr rfl fun k hk => ?_)
  have := z (R.erase i) (C.erase i)
  rw [ratio, ← hu, hu, pairs, ite_eq_right (ne_of_mem_erase hk), ← hu]
  field_simp
  ring

/-- Row i, with its partner separated from the other columns. -/
private lemma near_eq (hR : i ∈ R) (hC : i ∈ C) :
    η^2 * Z (pairs A (r^2) η) R C = near A r η R C i * (η * Z (pairs A (r^2) η) (R.erase i) C) +
      (r^2 + A i i) * Z (pairs A (r^2) η) (R.erase i) (C.erase i) := by
  set u := pairs A (r^2) η with hu
  have z (R C) : Z u R C ≠ 0 := (pos (pairs_nonneg hA (sq_nonneg r))).ne'
  rw [expand_row hR, ← add_sum_erase _ _ hC, near, add_mul, sum_mul, mul_add, mul_add, mul_sum]
  have e : η^2 * (u i i * Z u (R.erase i) (C.erase i)) = (r^2 + A i i) * Z u (R.erase i) (C.erase i) := by
    rw [hu, pairs, ite_eq_left rfl]
    field_simp
  have s : ∑ j ∈ C.erase i, η^2 * (u i j * Z u (R.erase i) (C.erase j)) =
      ∑ j ∈ C.erase i, A i j * ratio (fun i j => A j i) r η C (R.erase i) j * (η * Z u (R.erase i) C) := by
    refine sum_congr rfl fun j hj => ?_
    have := z (R.erase i) C
    rw [ratio, ← pairs_swap, ← hu, ← transpose u, ← transpose u, hu, pairs,
      ite_eq_right (ne_of_mem_erase hj).symm, ← hu]
    field_simp
    ring
  rw [e, s]
  ring

lemma near_pos : 0 < near A r η R C i :=
  add_pos_of_pos_of_nonneg he
      (sum_nonneg fun j _ => mul_nonneg (hA i j) (ratio_pos (fun i j => hA j i) he).le)

lemma far_pos : 0 < far A r η R C i :=
  add_pos_of_pos_of_nonneg he (sum_nonneg fun k _ => mul_nonneg (hA k i) (ratio_pos hA he).le)

/-- **The recursion for the messages**, with a possible loop at i. -/
theorem ratio_loop (hR : i ∈ R) (hC : i ∈ C) : ratio A r η R C i =
    far A r η R C i / (r^2 + A i i + near A r η R C i * far A r η R C i) := by
  have z (R C) := pos (R := R) (C := C) (pairs_nonneg (η := η) hA (sq_nonneg r))
  have f := far_eq (r := r) (R := R) hA he hC
  have n := near_eq (r := r) hA he hR hC
  have U := near_pos (r := r) (R := R) (C := C) (i := i) hA he
  have V := far_pos (r := r) (R := R) (C := C) (i := i) hA he
  have := hA i i
  rw [ratio, div_eq_div_iff (mul_pos he (z _ _)).ne' (by positivity)]
  refine mul_left_cancel₀ he.ne' ?_
  linear_combination (-far A r η R C i) * n - (r^2 + A i i) * f

/-- The recursion without a loop. -/
theorem ratio_eq (hR : i ∈ R) (hC : i ∈ C) (loop : A i i = 0) :
    ratio A r η R C i = Star.msg r (near A r η R C i) (far A r η R C i) := by
  rw [ratio_loop hA he hR hC, loop, add_zero, Star.msg]
end

/-- The probability that i is matched to its partner along the pair of weight r², with a possible loop. -/
theorem diag_loop [Fintype α] (hA : ∀ i j, 0 ≤ A i j) (he : 0 < η) : diag A (r^2) η i =
    r^2 / (r^2 + A i i + near A r η univ univ i * far A r η univ univ i) := by
  have z (R C) := pos (R := R) (C := C) (pairs_nonneg (η := η) hA (sq_nonneg r))
  have f := far_eq (r := r) (R := univ) hA he (mem_univ i)
  have n := near_eq (r := r) hA he (mem_univ i) (mem_univ i)
  have U := near_pos (r := r) (R := univ) (C := univ) (i := i) hA he
  have V := far_pos (r := r) (R := univ) (C := univ) (i := i) hA he
  have := hA i i
  rw [diag, div_mul_eq_mul_div, div_div,
      div_eq_div_iff (mul_pos (by positivity) (z _ _)).ne' (by positivity)]
  linear_combination (-r^2) * n + r^2 * near A r η univ univ i * f

/-- The probability without a loop. -/
theorem diag_eq [Fintype α] (hA : ∀ i j, 0 ≤ A i j) (he : 0 < η) (loop : A i i = 0) :
    diag A (r^2) η i = Star.pair r (near A r η univ univ i) (far A r η univ univ i) := by
  rw [diag_loop hA he, loop, add_zero, Star.pair]

end SparseLaw.Dimer
