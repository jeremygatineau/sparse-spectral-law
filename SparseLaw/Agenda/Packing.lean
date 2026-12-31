module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import SparseLaw.CycleWitness

@[expose] public section


/-! # Nonzero eigenvalues and disjoint cycles

A set S of vertices of a directed graph is *packed* if it is covered by disjoint directed cycles inside S, loops
included. In other words some permutation moves each vertex of S along an edge and maps S to itself. `packing E` is the
largest size L of such a set.

In the Leibniz formula for det(X - M) a permutation σ contributes a multiple of X^z, where z counts the fixed points with
M i i = 0. If the contribution is not zero, the other vertices are packed. So X^(n-L) divides the characteristic
polynomial, and a matrix supported on the edges has at most L nonzero eigenvalues (`nonzero_le`). A packed vertex has
outgoing and incoming walks of every length (`Packed.walks`). -/
open Finset Polynomial Matrix
namespace SparseLaw.Agenda

variable {V : Type} {E : V → V → Prop} {S : Finset V}

/-- S is covered by disjoint directed cycles inside S. -/
def Packed (E : V → V → Prop) (S : Finset V) : Prop :=
  ∃ σ : Equiv.Perm V, (∀ i ∈ S, σ i ∈ S) ∧ ∀ i ∈ S, E i (σ i)

/-- A packed vertex has outgoing and incoming walks of every length. -/
lemma Packed.walks [Finite V] (h : Packed E S) {i : V} (hi : i ∈ S) (k : ℕ) :
    WalkAt E i k ∧ WalkAt (fun v w => E w v) i k := by
  obtain ⟨σ, inv, edge⟩ := h
  have pow (m : ℕ) : (σ^m) i ∈ S := by
    induction m with
    | zero => exact hi
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact inv _ ih
  have zpow (m : ℤ) : (σ^m) i ∈ S := by
    obtain ⟨j, e⟩ := (isOfFinOrder_of_finite σ).mem_powers_iff_mem_zpowers.2 ⟨m, rfl⟩
    exact (congrArg (· i) e : (σ^j) i = (σ^m) i) ▸ pow j
  let o : Orbit E := {
    vertex := fun m => (σ^m) i
    period := orderOf σ
    positive := orderOf_pos σ
    repeats := fun m => by rw [_root_.zpow_add, zpow_natCast, pow_orderOf_eq_one, mul_one]
    edge := fun m => by
      have := edge _ (zpow m)
      rwa [← Equiv.Perm.mul_apply, ← zpow_one_add, add_comm] at this }
  simpa [o] using walks_both_ways o k 0

variable [Fintype V]

open Classical in
/-- The largest number L of vertices covered by disjoint directed cycles, loops included. -/
noncomputable def packing (E : V → V → Prop) : ℕ := (univ.filter (Packed E)).sup card

lemma Packed.card_le (h : Packed E S) : #S ≤ packing E := by
  classical
  exact le_sup (f := card) (mem_filter.2 ⟨mem_univ _, h⟩)

lemma exists_packed (E : V → V → Prop) : ∃ S, Packed E S ∧ #S = packing E := by
  classical
  have ne : (univ.filter (Packed E)).Nonempty := ⟨∅, by simp [Packed]⟩
  obtain ⟨S, hS, e⟩ := exists_mem_eq_sup _ ne card
  exact ⟨S, (mem_filter.1 hS).2, e.symm⟩

variable [DecidableEq V] {K : Type*} [Field K] {M : Matrix V V K}

/-- The characteristic polynomial is divisible by X^(n-L). -/
lemma X_pow_dvd_charpoly (h : ∀ i j, M i j ≠ 0 → E i j) :
    (X : K[X])^(Fintype.card V - packing E) ∣ M.charpoly := by
  classical
  rw [Matrix.charpoly, Matrix.det_apply]
  refine dvd_sum fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine Dvd.dvd.mul_left ?_ _
  by_cases moved : ∃ i, σ i ≠ i ∧ M (σ i) i = 0
  · obtain ⟨i, ne, z⟩ := moved
    rw [prod_eq_zero (mem_univ i) (by simp [charmatrix_apply_ne _ _ _ ne, z])]
    exact dvd_zero _
  push Not at moved
  let Z := univ.filter fun i => σ i = i ∧ M i i = 0
  have memZ (i : V) : i ∈ Zᶜ ↔ (σ i = i → M i i ≠ 0) := by simp [Z]
  have packed : Packed E Zᶜ := by
    refine ⟨σ.symm, fun i hi => (memZ _).2 fun e => ?_, fun i hi => h _ _ ?_⟩
    · rw [σ.apply_symm_apply] at e
      rw [← e]; exact (memZ i).1 hi (σ.symm_apply_eq.1 e.symm).symm
    · by_cases e : σ i = i
      · rw [σ.symm_apply_eq.2 e.symm]; exact (memZ i).1 hi e
      · simpa using moved (σ.symm i) fun e' => e (by
          rw [σ.apply_symm_apply] at e'; exact (σ.symm_apply_eq.1 e'.symm).symm)
  have card : Fintype.card V - packing E ≤ #Z := by
    have := packed.card_le
    rw [card_compl] at this
    omega
  refine (pow_dvd_pow _ card).trans ?_
  rw [← prod_mul_prod_compl Z]
  refine Dvd.dvd.mul_right (dvd_of_eq ?_) _
  rw [← prod_const]
  refine prod_congr rfl fun i hi => ?_
  obtain ⟨-, e, z⟩ := mem_filter.1 hi
  rw [e, charmatrix_apply_eq, z, map_zero, sub_zero]

/-- **At most L eigenvalues are nonzero**, counted with algebraic multiplicity. -/
theorem nonzero_le (h : ∀ i j, M i j ≠ 0 → E i j) :
    Fintype.card V ≤ M.charpoly.rootMultiplicity 0 + packing E := by
  have := (le_rootMultiplicity_iff M.charpoly_monic.ne_zero (a := 0)).2 (by simpa using X_pow_dvd_charpoly h)
  omega

end SparseLaw.Agenda
