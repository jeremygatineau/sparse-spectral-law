module

public import SparseLaw.Tree.Moments

@[expose] public section


/-! Raw moments of a shifted Poisson sum, including signed summands and shifts.
Distinguish one child, exchange it with the last, and shift the Poisson weights.
The binomial identity then needs only moments up to the order being computed. -/
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
noncomputable section
namespace SparseLaw.AmplitudeEdge
open PoissonMoments PoissonLaw Stationary Stationary.Tree

variable {d : ℝ≥0} {y : Env → ℝ}

private lemma swap_term (my : Measurable y) (a : ℝ) (k n i : ℕ) (hi : i ∈ range (n+1)) :
    IdentDistrib (fun w => childMessage y i w * input (childMessage y) a d (n+1) w ^ k)
      (fun w => childMessage y n w * input (childMessage y) a d (n+1) w ^ k) (poisson d) (poisson d) := by
  let X := fun w j => childMessage y j w
  have S := (root_step d a my).2
  have mX : Measurable X := measurable_pi_iff.mpr S.measurable
  let e := Equiv.swap i n
  let r := fun z : ℕ → ℝ => fun j => z (e j)
  have mr : Measurable r := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have eq : (poisson d).map X = Measure.infinitePi (fun _ : ℕ => (poisson d).map y) := by
    rw [show X = (fun w j => childMessage y j w) from rfl,
      (iIndepFun_iff_map_fun_eq_infinitePi_map S.measurable).mp S.iid]
    simp only [(S.children _).map_eq]
  have h : IdentDistrib X (r ∘ X) (poisson d) (poisson d) :=
    ⟨mX.aemeasurable, (mr.comp mX).aemeasurable, by
      rw [← Measure.map_map mr mX, eq, infinitePi_map_reindex _ e.injective]⟩
  have hA (z) : inputSum d a (n+1) (r z) = inputSum d a (n+1) z := by
    unfold inputSum input
    congr 2
    refine sum_bijective e e.bijective ?_ (fun j _ => rfl)
    intro j
    by_cases h : j = i
    · subst j; simp [e, hi]
    by_cases g : j = n
    · subst j; simp [e, hi]
    rw [show e j = j from Equiv.swap_apply_of_ne_of_ne h g]
  have E := h.comp ((measurable_pi_apply i).mul ((measurable_inputSum d a (n+1)).pow_const k))
  simpa only [Function.comp_def, Pi.mul_apply, Pi.pow_apply, hA,
    show ∀ z, r z i = z n by simp [r, e]] using! E

/-- The distinguished-block recursion at a real shift, with signed children. -/
theorem shifted_moment (hd : 0 < (d:ℝ)) (my : Measurable y) (a : ℝ) (k : ℕ)
    (hy : MemLp y (k+1 : ℕ) (poisson d)) :
    let V := fun w => a + side d true y w
    (∫ w, V w ^ (k+1) ∂poisson d) = a * (∫ w, V w ^ k ∂poisson d) +
      ∑ i ∈ range (k+1), (k.choose i : ℝ) / d^i *
        ((∫ w, y w ^ (i+1) ∂poisson d) * ∫ w, V w ^ (k-i) ∂poisson d) := by
  intro V
  let μ := poisson d
  let X := childMessage y
  let U := input X a d
  have S := (root_step d a my).2
  have hv : MemLp V (k+1 : ℕ) μ := (memLp_const a).add (memLp_side hd my hy)
  have mix : Mixture μ d a V X := by
    rw [show V = branchInput offspring d a true y from funext fun w => (branchInput_side a y w).symm]
    exact S.mix
  let c (i : ℕ) := (k.choose i : ℝ) / (d:ℝ)^i * (∫ w, y w ^ (i+1) ∂μ)
  let P (x : ℝ) := ∑ i ∈ range (k+1), c i * x^(k-i)
  have mV : Measurable V := measurable_const.add (measurable_side my)
  have iP {T : Env → ℝ} (h : MemLp T (k+1 : ℕ) μ) (i : ℕ) :
      Integrable (fun w => c i * T w ^ (k-i)) μ :=
    (integrable_pow_of_memLp h (by omega : k-i ≤ k+1)).const_mul _
  have last (n : ℕ) : Mean μ (fun w => X n w * U (n+1) w ^ k) (∫ w, P (U n w) ∂μ) := by
    have hU : MemLp (U n) (k+1 : ℕ) μ := by
      change MemLp (fun w => a + (∑ i ∈ range n, childMessage y i w) / (d:ℝ)) (k+1 : ℕ) (poisson d)
      simp only [div_eq_inv_mul]
      exact (memLp_const a).add ((memLp_finsetSum (f := childMessage y) (range n) fun i _ =>
        (S.children i).memLp_iff.mpr hy).const_mul _)
    have ind : IndepFun (X n) (U n) μ := by
      have I := S.iid.indepFun_finsetSum_of_notMem S.measurable (s := range n) (i := n) (by simp)
      simpa [Function.comp_def, U, input, sum_apply, X] using!
        I.symm.comp measurable_id (show Measurable (fun x : ℝ => a+x/d) by fun_prop)
    let f (i : ℕ) (w : Env) := (k.choose i : ℝ) / d^i * (X n w ^ (i+1) * U n w ^ (k-i))
    have term i (hi : i ∈ range (k+1)) :
        Mean μ (f i) (c i * ∫ w, U n w ^ (k-i) ∂μ) := by
      have m : Mean μ (fun w => X n w ^ (i+1)) (∫ w, y w ^ (i+1) ∂μ) :=
        ⟨integrable_pow_of_memLp ((S.children n).memLp_iff.mpr hy)
          (by have := mem_range.mp hi; omega), (S.children n).pow.integral_eq⟩
      have l : Mean μ (fun w => U n w ^ (k-i)) _ := ⟨integrable_pow_of_memLp hU (by omega), rfl⟩
      unfold c
      rw [mul_assoc]
      exact (m.mul l (ind.comp (φ := fun x => x^(i+1)) (ψ := fun x => x^(k-i)) (by fun_prop) (by fun_prop))).scale _
    have ex w : X n w * U (n+1) w ^ k = ∑ i ∈ range (k+1), f i w := by
      rw [show U (n+1) w = X n w / d + U n w by simp only [U, input, sum_range_succ]; ring,
        add_pow, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [f, div_pow, pow_succ]; ring
    simp only [ex, P]
    refine ⟨integrable_finsetSum _ fun i hi => (term i hi).int, ?_⟩
    rw [integral_finsetSum _ fun i hi => (term i hi).int, integral_finsetSum _ fun i _ => iP hU i]
    exact sum_congr rfl fun i hi => by rw [(term i hi).eq, integral_const_mul]
  have mX : ∀ i, AEMeasurable (X i) μ := fun i => (S.measurable i).aemeasurable
  have H := mix.hasSum_integral mV.aemeasurable mX (f := P)
    (by unfold P; fun_prop)
    (integrable_finsetSum _ fun i _ => iP hv i)
  have J := mix.hasSum_integral mV.aemeasurable mX (f := fun x => x^(k+1)-a*x^k) (by fun_prop)
    ((integrable_pow_of_memLp hv le_rfl).sub ((integrable_pow_of_memLp hv (by omega : k ≤ k+1)).const_mul _))
  have E : (∫ w, V w ^ (k+1)-a*V w^k ∂μ) = ∫ w, P (V w) ∂μ := by
    refine J.unique ?_
    rw [← hasSum_nat_add_iff' 1]
    simp only [sum_range_one, input, range_zero, sum_empty, zero_div, add_zero, pow_succ a,
      mul_comm (a^k) a, sub_self, integral_zero, mul_zero, sub_zero]
    refine H.congr_fun fun n => ?_
    have B i (hi : i ∈ range (n+1)) := swap_term (d := d) my a k n i hi
    have ex w : U (n+1) w ^ (k+1)-a*U (n+1) w^k =
        (∑ i ∈ range (n+1), X i w * U (n+1) w^k) / d := by
      rw [← sum_mul]; simp only [U, input, pow_succ]; ring
    symm
    change _ = poissonWeight d (n+1) * ∫ w, U (n+1) w ^ (k+1)-a*U (n+1) w^k ∂μ
    simp only [ex]
    rw [integral_div, integral_finsetSum _ fun i hi => (B i hi).integrable_iff.mpr (last n).int,
      sum_congr rfl (fun i hi => (B i hi).integral_eq), sum_const, card_range, nsmul_eq_mul, (last n).eq]
    simp only [poissonWeight, Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_succ, U, X, μ]
    field_simp
  rw [integral_sub (integrable_pow_of_memLp hv le_rfl)
    ((integrable_pow_of_memLp hv (by omega : k ≤ k+1)).const_mul _), integral_const_mul,
    sub_eq_iff_eq_add', show (∫ w, P (V w) ∂μ) = _ from integral_finsetSum _ fun i _ => iP hv i] at E
  exact E.trans (congrArg (_ + ·) (sum_congr rfl fun i _ => by rw [integral_const_mul]; simp only [c, mul_assoc, μ]))

end SparseLaw.AmplitudeEdge
