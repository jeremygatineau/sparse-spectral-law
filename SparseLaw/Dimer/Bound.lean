module

public import Mathlib.Analysis.MeanInequalities
public import SparseLaw.Agenda.Packing
public import SparseLaw.Dimer.Sum

@[expose] public section


/-! # Cycle packings and the monomer-dimer sum

Let A be a nonnegative matrix of size n that is at least one on the edges of a directed graph, L the packing
number of the graph, and q > 0. Give the pair (i,j) the weight A i j, plus q if i = j, and every unmatched
row or column the weight η. Up to the factor η^(2n) the monomer-dimer sum is Z(q) = `Z (pairs A q η)`. Let D
be the number of matched pairs (i,i), where a loop at i reduces the count of this pair to q/(q + A i i). Its
mean is Σ_i `diag i`.

* By Jensen's inequality log(Q/q) E_q D ≤ log Z(Q) - log Z(q) for all q, Q > 0 (`jensen`).
* A largest packing extends by pairs (i,i) to a perfect matching, so η^(2n) Z(q) ≥ q^(n-L)
  (`packing_le`).
* Z(Q) is at most a product over the rows (`le_prod`).

Use the first inequality from q to p and from p to Q. This gives (`packing_diag_le`)

  (n-L) log q + log(p/q) E_q D + log(Q/p) E_p D ≤ n log Q + Σ_i (η² + Σ_j A i j)/Q. -/
open Finset Real
noncomputable section
namespace SparseLaw.Dimer

variable {α : Type} [DecidableEq α] {A : α → α → ℝ} {q Q η : ℝ}

/-- The weights divided by η², so that unmatched vertices have weight one. -/
def pairs (A : α → α → ℝ) (q η : ℝ) (i j : α) : ℝ := ((if i = j then q else 0) + A i j) / η^2

lemma pairs_nonneg (hA : ∀ i j, 0 ≤ A i j) (hq : 0 ≤ q) (i j : α) : 0 ≤ pairs A q η i j := by
  unfold pairs
  have := hA i j
  split_ifs <;> positivity

variable [Fintype α]

/-- The probability that row i is matched to column i along the pair of weight q. -/
def diag (A : α → α → ℝ) (q η : ℝ) (i : α) : ℝ :=
  q/η^2 * Z (pairs A q η) (univ.erase i) (univ.erase i) / Z (pairs A q η) univ univ

/-- Changing q to Q multiplies the weight of a matching by at least exp(log(Q/q) D). -/
private lemma weight_ratio (hA : ∀ i j, 0 ≤ A i j) (hq : 0 < q) (hQ : 0 < Q) (M : Finset (α × α)) :
    weight (pairs A q η) M * exp (∑ i, if (i,i) ∈ M then log (Q/q) * (q/(q + A i i)) else 0) ≤
      weight (pairs A Q η) M := by
  have e : ∑ i, (if (i,i) ∈ M then log (Q/q) * (q/(q + A i i)) else 0) =
      ∑ e ∈ M, if e.1 = e.2 then log (Q/q) * (q/(q + A e.1 e.1)) else 0 := by
    rw [← sum_filter, ← sum_filter]
    refine sum_nbij' (fun i => (i,i)) Prod.fst ?_ ?_ ?_ ?_ ?_
    · exact fun i hi => mem_filter.2 ⟨(mem_filter.1 hi).2, rfl⟩
    · rintro ⟨i, j⟩ h
      obtain ⟨h, rfl : i = j⟩ := mem_filter.1 h
      exact mem_filter.2 ⟨mem_univ _, h⟩
    · exact fun _ _ => rfl
    · rintro ⟨i, j⟩ h
      obtain ⟨-, rfl : i = j⟩ := mem_filter.1 h
      rfl
    · exact fun _ _ => rfl
  rw [e, exp_sum, weight, weight, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun e _ => mul_nonneg (pairs_nonneg hA hq.le _ _) (exp_pos _).le) fun e _ => ?_
  obtain ⟨i, j⟩ := e
  by_cases h : i = j
  · subst h
    have p : 0 < q + A i i := add_pos_of_pos_of_nonneg hq (hA i i)
    -- the weighted inequality of the means for the two parts of the weight
    have am := Real.geom_mean_le_arith_mean2_weighted (w₁ := q/(q + A i i)) (w₂ := A i i/(q + A i i))
      (p₁ := Q/q) (p₂ := 1) (by positivity) (div_nonneg (hA i i) p.le) (by positivity) zero_le_one
      (by rw [← add_div, div_self p.ne'])
    rw [one_rpow, mul_one, rpow_def_of_pos (div_pos hQ hq)] at am
    simp only [pairs, ite_true]
    refine (mul_le_mul_of_nonneg_left am (div_nonneg p.le (sq_nonneg η))).trans_eq ?_
    field_simp
  · simp [pairs, h]

/-- **Jensen's inequality** for the number of matched pairs (i,i). -/
theorem jensen (hA : ∀ i j, 0 ≤ A i j) (hq : 0 < q) (hQ : 0 < Q) :
    Z (pairs A q η) univ univ * exp (log (Q/q) * ∑ i, diag A q η i) ≤ Z (pairs A Q η) univ univ := by
  set u := pairs A q η
  have hu := pairs_nonneg (η := η) hA hq.le
  have zp : 0 < Z u univ univ := pos hu
  set x : Finset (α × α) → ℝ := fun M => ∑ i, if (i,i) ∈ M then log (Q/q) * (q/(q + A i i)) else 0
  set m := log (Q/q) * ∑ i, diag A q η i
  have mean : ∑ M ∈ matchings univ univ, weight u M * x M = Z u univ univ * m := by
    simp only [x, mul_sum, m]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have p : 0 < q + A i i := add_pos_of_pos_of_nonneg hq (hA i i)
    simp only [mul_ite, mul_zero]
    rw [← sum_filter, ← sum_mul, sum_through (mem_univ i) (mem_univ i)]
    simp only [diag, u, pairs, ite_true]
    change _ = Z u univ univ * (_ * (_ / Z u univ univ))
    field_simp
  calc Z u univ univ * exp m = ∑ M ∈ matchings univ univ, weight u M * (exp m * (1 + (x M - m))) := by
        have : ∀ M, weight u M * (exp m * (1 + (x M - m))) =
          exp m * (1 - m) * weight u M + exp m * (weight u M * x M) := fun M => by ring
        simp only [this]
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, mean]
        change _ = exp m * (1 - m) * Z u univ univ + _
        ring
    _ ≤ ∑ M ∈ matchings univ univ, weight u M * exp (x M) := by
        refine sum_le_sum fun M _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg hu M)
        have := mul_le_mul_of_nonneg_left (add_one_le_exp (x M - m)) (exp_pos m).le
        rwa [← exp_add, add_sub_cancel, add_comm (x M - m)] at this
    _ ≤ _ := sum_le_sum fun M _ => weight_ratio hA hq hQ M

open SparseLaw.Agenda

/-- **A packing gives a perfect matching** with weight at least q^(n-L). -/
theorem packing_le {E : α → α → Prop} (hA : ∀ i j, 0 ≤ A i j) (hE : ∀ i j, E i j → 1 ≤ A i j)
    (hq : 0 < q) (he : 0 < η) : q^(Fintype.card α - packing E) / (η^2)^Fintype.card α ≤
        Z (pairs A q η) univ univ := by
  obtain ⟨S, ⟨σ, inv, edge⟩, card⟩ := exists_packed E
  let f (i : α) := if i ∈ S then σ i else i
  have inj : Function.Injective f := by
    have onto : S.image σ = S :=
      eq_of_subset_of_card_le (image_subset_iff.2 inv) (card_image_of_injective _ σ.injective).ge
    have out (i) (hi : i ∉ S) : σ.symm i ∉ S := fun h => hi (by simpa using inv _ h)
    intro i j h
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp only [f, hi, hj, ite_true, ite_false] at h
    · exact σ.injective h
    · exact absurd (h ▸ inv i hi) hj
    · exact absurd (h ▸ inv j hj) hi
    · exact h
  have injg : Function.Injective fun i => (i, f i) := fun i j h => congrArg Prod.fst h
  let M := univ.image fun i => (i, f i)
  have mem : M ∈ matchings univ univ := by
    refine mem_matchings.2 ⟨by simp, ?_, ?_⟩ <;>
      (rw [coe_image, coe_univ, Set.image_univ]
       rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h)
    · exact congrArg (fun i => (i, f i)) h
    · exact congrArg (fun i => (i, f i)) (inj h)
  refine le_trans ?_ (single_le_sum (fun M _ => weight_nonneg (pairs_nonneg hA hq.le) M) mem)
  rw [weight, prod_image injg.injOn]
  have low : ∏ i, (if i ∈ S then 1 else q)/η^2 = q^(Fintype.card α - packing E) / (η^2)^Fintype.card α := by
    rw [prod_div_distrib, prod_const, card_univ, prod_ite, prod_const_one, one_mul, prod_const, ← card,
        ← card_compl]
    congr 3; ext i; simp
  rw [← low]
  refine prod_le_prod₀ (fun i _ => by split_ifs <;> positivity) fun i _ => div_le_div_of_nonneg_right ?_
      (sq_nonneg η)
  by_cases hi : i ∈ S
  · simp only [f, hi, ite_true]
    have := hE _ _ (edge i hi)
    split_ifs <;> linarith
  · simpa [f, hi] using hA i i

/-- **The packing number and the mean number of matched pairs** at two values q and p. -/
theorem packing_diag_le {E : α → α → Prop} {p : ℝ} (hA : ∀ i j, 0 ≤ A i j) (hE : ∀ i j, E i j → 1 ≤ A i j)
    (hq : 0 < q) (hp : 0 < p) (hQ : 0 < Q) (he : 0 < η) :
    (Fintype.card α - packing E) * log q + log (p/q) * ∑ i, diag A q η i + log (Q/p) * ∑ i, diag A p η i ≤
      Fintype.card α * log Q + (∑ i, (η^2 + ∑ j, A i j))/Q := by
  have L : packing E ≤ Fintype.card α := by
    obtain ⟨S, -, h⟩ := exists_packed E; exact h ▸ card_le_univ S
  have e2 : 0 < η^2 := by positivity
  have up : Z (pairs A Q η) univ univ ≤ Q^Fintype.card α * exp ((∑ i, (η^2 + ∑ j, A i j))/Q) /
      (η^2)^Fintype.card α := by
    refine (le_prod (pairs_nonneg hA hQ.le) _ _).trans ?_
    rw [sum_div, exp_sum, ← card_univ, ← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_div_distrib]
    refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
    · exact add_nonneg zero_le_one (sum_nonneg fun j _ => pairs_nonneg hA hQ.le i j)
    · simp only [pairs]
      rw [← sum_div, sum_add_distrib, sum_ite_eq univ i, ite_eq_left (mem_univ i), le_div_iff₀ e2, add_mul,
          one_mul,
        div_mul_cancel₀ _ e2.ne']
      have h := mul_le_mul_of_nonneg_left (add_one_le_exp ((η^2 + ∑ j, A i j)/Q)) hQ.le
      rw [mul_add, mul_one, mul_div_cancel₀ _ hQ.ne'] at h
      linarith
  have J := mul_le_mul_of_nonneg_right (jensen (η := η) hA hq hp) (exp_pos (log (Q/p) * ∑ i, diag A p η i)).le
  have H := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (packing_le hA hE hq he) (exp_pos _).le)
    (exp_pos _).le).trans
    (J.trans ((jensen (η := η) hA hp hQ).trans up))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)] at H
  have := log_le_log (by positivity) H
  rw [log_mul (by positivity) (exp_pos _).ne', log_mul (by positivity) (exp_pos _).ne',
      log_mul (by positivity) (exp_pos _).ne',
    log_exp, log_exp, log_exp, log_pow, log_pow, Nat.cast_sub L] at this
  exact this

end SparseLaw.Dimer
