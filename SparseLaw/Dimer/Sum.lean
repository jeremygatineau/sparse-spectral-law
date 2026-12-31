module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section


/-! # The monomer-dimer sum of a bipartite graph

Rows R and columns C are matched along pairs (i,j) with weights u i j ≥ 0. A matching is a set of pairs that
uses each row and each column at most once, and `Z u R C` is the sum over the matchings of the products of
their weights. Unmatched rows and columns have weight one.

A row i is unmatched or matched to one column j. This gives the expansion (`expand_row`)

  Z(R, C) = Z(R - i, C) + Σ_j u i j Z(R - i, C - j),

and the same holds for columns (`expand_col`), since exchanging rows and columns does not change the sum
(`transpose`). -/
open Finset
noncomputable section
namespace SparseLaw.Dimer

variable {α : Type} [DecidableEq α] {u : α → α → ℝ} {R C : Finset α} {i j : α}

/-- Each row and each column is used at most once. -/
def Matching (M : Finset (α × α)) : Prop :=
  Set.InjOn Prod.fst (M : Set (α × α)) ∧ Set.InjOn Prod.snd (M : Set (α × α))

open Classical in
/-- The matchings between the rows R and the columns C. -/
def matchings (R C : Finset α) : Finset (Finset (α × α)) := (R ×ˢ C).powerset.filter Matching

/-- The product of the weights of the pairs of M. -/
def weight (u : α → α → ℝ) (M : Finset (α × α)) : ℝ := ∏ e ∈ M, u e.1 e.2

/-- The monomer-dimer sum. -/
def Z (u : α → α → ℝ) (R C : Finset α) : ℝ := ∑ M ∈ matchings R C, weight u M

omit [DecidableEq α] in
lemma mem_matchings {M : Finset (α × α)} : M ∈ matchings R C ↔ M ⊆ R ×ˢ C ∧ Matching M := by
  simp [matchings]

omit [DecidableEq α] in
lemma empty_mem : ∅ ∈ matchings R C := mem_matchings.2 ⟨empty_subset _, by simp [Matching]⟩

omit [DecidableEq α] in
lemma weight_nonneg (hu : ∀ i j, 0 ≤ u i j) (M : Finset (α × α)) : 0 ≤ weight u M :=
  prod_nonneg fun _ _ => hu _ _

omit [DecidableEq α] in
/-- The empty matching has weight one. -/
lemma one_le (hu : ∀ i j, 0 ≤ u i j) : 1 ≤ Z u R C := by
  exact (prod_empty.symm.le).trans
    (single_le_sum (f := weight u) (fun M _ => weight_nonneg hu M) (empty_mem (R := R) (C := C)))

omit [DecidableEq α] in
lemma pos (hu : ∀ i j, 0 ≤ u i j) : 0 < Z u R C := one_pos.trans_le (one_le hu)

/-- The matchings that contain the pair (i,j) are the matchings without row i and column j. -/
lemma sum_through (hi : i ∈ R) (hj : j ∈ C) :
    ∑ M ∈ (matchings R C).filter ((i,j) ∈ ·), weight u M = u i j * Z u (R.erase i) (C.erase j) := by
  rw [Z, mul_sum]
  refine sum_nbij' (·.erase (i,j)) (insert (i,j)) ?_ ?_ ?_ ?_ ?_
  · intro M hM
    obtain ⟨hM, h⟩ := mem_filter.1 hM
    obtain ⟨s, a, b⟩ := mem_matchings.1 hM
    refine mem_matchings.2 ⟨fun e he => ?_, a.mono (coe_subset.2 (erase_subset _ _)),
      b.mono (coe_subset.2 (erase_subset _ _))⟩
    obtain ⟨ne, he⟩ := mem_erase.1 he
    have := mem_product.1 (s he)
    exact mem_product.2 ⟨mem_erase.2 ⟨fun c => ne (a he h c), this.1⟩,
      mem_erase.2 ⟨fun c => ne (b he h c), this.2⟩⟩
  · intro M hM
    obtain ⟨s, a, b⟩ := mem_matchings.1 hM
    have out (e) (he : e ∈ M) : e.1 ≠ i ∧ e.2 ≠ j :=
      ⟨(mem_erase.1 (mem_product.1 (s he)).1).1, (mem_erase.1 (mem_product.1 (s he)).2).1⟩
    refine mem_filter.2 ⟨mem_matchings.2 ⟨?_, ?_, ?_⟩, mem_insert_self _ _⟩
    · refine insert_subset (mem_product.2 ⟨hi, hj⟩) (s.trans ?_)
      exact product_subset_product (erase_subset _ _) (erase_subset _ _)
    · rw [coe_insert, Set.injOn_insert fun h => (out _ h).1 rfl]
      exact ⟨a, fun ⟨e, he, h⟩ => (out e he).1 h⟩
    · rw [coe_insert, Set.injOn_insert fun h => (out _ h).1 rfl]
      exact ⟨b, fun ⟨e, he, h⟩ => (out e he).2 h⟩
  · exact fun M hM => insert_erase (mem_filter.1 hM).2
  · intro M hM
    exact erase_insert fun h => (mem_erase.1 (mem_product.1 ((mem_matchings.1 hM).1 h)).1).1 rfl
  · exact fun M hM => (mul_prod_erase M _ (mem_filter.1 hM).2).symm

/-- Row i is unmatched or matched to one column. -/
theorem expand_row (hi : i ∈ R) :
    Z u R C = Z u (R.erase i) C + ∑ j ∈ C, u i j * Z u (R.erase i) (C.erase j) := by
  have free : (matchings R C).filter (fun M => ∀ j ∈ C, (i,j) ∉ M) = matchings (R.erase i) C := by
    ext M
    rw [mem_filter, mem_matchings, mem_matchings]
    constructor
    · rintro ⟨⟨s, m⟩, h⟩
      refine ⟨fun e he => mem_product.2 ⟨mem_erase.2 ⟨fun c => ?_, (mem_product.1 (s he)).1⟩,
        (mem_product.1 (s he)).2⟩, m⟩
      exact h e.2 (mem_product.1 (s he)).2 (by rwa [← c])
    · rintro ⟨s, m⟩
      exact ⟨⟨s.trans (product_subset_product_left (erase_subset _ _)), m⟩,
        fun j _ h => (mem_erase.1 (mem_product.1 (s h)).1).1 rfl⟩
  have used : (matchings R C).filter (fun M => ¬ ∀ j ∈ C, (i,j) ∉ M) =
      C.biUnion fun j => (matchings R C).filter ((i,j) ∈ ·) := by
    ext M; simp only [mem_filter, mem_biUnion, not_forall, not_not]; tauto
  rw [Z, ← sum_filter_add_sum_filter_not _ (fun M => ∀ j ∈ C, (i,j) ∉ M), free, used, sum_biUnion]
  · exact congrArg _ (sum_congr rfl fun j hj => sum_through hi hj)
  · intro j _ k _ ne
    refine disjoint_left.2 fun M hj hk => ne ?_
    obtain ⟨hM, h⟩ := mem_filter.1 hj
    exact congrArg Prod.snd ((mem_matchings.1 hM).2.1 h (mem_filter.1 hk).2 rfl)

omit [DecidableEq α] in
/-- Exchanging rows and columns. -/
lemma transpose (u : α → α → ℝ) (R C : Finset α) : Z u R C = Z (fun i j => u j i) C R := by
  have key (R C : Finset α) (M) (h : M ∈ matchings R C) :
      M.map (Equiv.prodComm α α).toEmbedding ∈ matchings C R := by
    obtain ⟨s, a, b⟩ := mem_matchings.1 h
    refine mem_matchings.2 ⟨fun e he => ?_, ?_, ?_⟩
    · obtain ⟨f, hf, rfl⟩ := mem_map.1 he
      exact mem_product.2 (mem_product.1 (s hf)).symm
    all_goals
      rw [coe_map]
      rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ h
    · exact congrArg _ (b he hf h)
    · exact congrArg _ (a he hf h)
  have inv (M : Finset (α × α)) :
      (M.map (Equiv.prodComm α α).toEmbedding).map (Equiv.prodComm α α).toEmbedding = M := by
    ext e; simp
  exact sum_nbij' _ _ (key R C) (key C R) (fun M _ => inv M) (fun M _ => inv M)
    fun M _ => by simp [weight]

/-- Column j is unmatched or matched to one row. -/
theorem expand_col (hj : j ∈ C) :
    Z u R C = Z u R (C.erase j) + ∑ i ∈ R, u i j * Z u (R.erase i) (C.erase j) := by
  rw [transpose, expand_row hj, transpose u R]
  exact congrArg _ (sum_congr rfl fun i _ => by rw [transpose u (R.erase i)])

/-- The sum is at most the product over the rows of the sums of their weights. -/
theorem le_prod (hu : ∀ i j, 0 ≤ u i j) (R C : Finset α) :
    Z u R C ≤ ∏ i ∈ R, (1 + ∑ j ∈ C, u i j) := by
  have mono (R : Finset α) (j) : Z u R (C.erase j) ≤ Z u R C := by
    refine sum_le_sum_of_subset_of_nonneg (fun M hM => ?_) fun M _ _ => weight_nonneg hu M
    obtain ⟨s, m⟩ := mem_matchings.1 hM
    exact mem_matchings.2 ⟨s.trans (product_subset_product_right (erase_subset _ _)), m⟩
  induction R using Finset.induction_on with
  | empty =>
    rw [prod_empty, Z, show matchings ∅ C = {∅} from eq_singleton_iff_unique_mem.2
      ⟨empty_mem, fun M hM => subset_empty.1 (by simpa using (mem_matchings.1 hM).1)⟩, sum_singleton]
    exact prod_empty.le
  | insert i R hi ih =>
    rw [expand_row (mem_insert_self i R), erase_insert hi, prod_insert hi, add_mul, one_mul, sum_mul]
    refine add_le_add ih (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((mono R j).trans ih) (hu i j))

end SparseLaw.Dimer
