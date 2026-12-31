module

public import SparseLaw.Slope.TaylorLawRegular

@[expose] public section


/-! # Uniform Taylor error without an extra test derivative

At order r the top derivative is Lipschitz. Apply the segment mean
value inequality to the remainder and induct on r. This spends only
r+1 orders of divided differences. -/
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SparseLaw.Slope.LogInsert.Nodes
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set ℝ} {r : ℕ} {C : ℝ} {f : ℝ → E}

def polyWithin (S : Set ℝ) (r : ℕ) (f : ℝ → E) (x h : ℝ) :=
  ∑ i ∈ Finset.range (r+1), ((i.factorial : ℝ)⁻¹ * h^i) • iteratedDerivWithin i f S x

lemma within_zero (S : Set ℝ) (r : ℕ) (f : ℝ → E) (x : ℝ) : polyWithin S r f x 0 = f x := by
  rw [polyWithin,Finset.sum_range_succ']
  simp

lemma within_deriv (S : Set ℝ) (r : ℕ) (f : ℝ → E) (x h : ℝ) :
    HasDerivAt (polyWithin S (r+1) f x) (polyWithin S r (derivWithin f S) x h) h := by
  unfold polyWithin
  simp_rw [Finset.sum_range_succ' (n := r+1),pow_zero]
  apply HasDerivAt.add_const
  refine HasDerivAt.fun_sum (A' := fun i => ((i.factorial : ℝ)⁻¹ * h^i) •
    iteratedDerivWithin i (derivWithin f S) S x) ?_
  intro i _
  refine (((((hasDerivAt_id' h).pow (i+1)).const_mul ((↑(i+1).factorial : ℝ)⁻¹))).smul_const
    (iteratedDerivWithin (i+1) f S x)).congr_deriv ?_
  rw [iteratedDerivWithin_succ',Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
  congr 1
  field_simp

variable [CompleteSpace E]

theorem within_remainder {S : Set ℝ} (h : RectSlopes C (r+1) I univ (fun x _ => f x)) (p : 0 ≤ C)
    (a : UniqueDiffOn ℝ I) (s : I ⊆ S) (o : ∀ y ∈ I, I ∈ 𝓝[S] y)
    (x v : ℝ) (m : ∀ t ∈ Icc (0:ℝ) 1, x+v*t ∈ I) :
    ‖f (x+v) - polyWithin S r f x v‖ ≤ derivativeCost r*C * |v|^(r+1) := by
  have l : x ∈ I := by simpa using m 0 (left_mem_Icc.mpr zero_le_one)
  induction r generalizing f C v with
  | zero =>
    have j : x+v ∈ I := by simpa using m 1 (right_mem_Icc.mpr zero_le_one)
    have b := (h.lip (mem_univ 0)).dist_le_mul (x+v) j x l
    simpa only [polyWithin,Finset.sum_range_one,Nat.factorial_zero,Nat.cast_one,
      inv_one,pow_zero,one_mul,one_smul,iteratedDerivWithin_zero,derivativeCost,zero_add,pow_one,
      dist_eq_norm,Real.norm_eq_abs,add_sub_cancel_left,Real.coe_toNNReal _ p] using b
  | succ r ih =>
    let g := derivWithin f S
    have d (y : ℝ) (z : y ∈ I) : HasDerivWithinAt f (g y) I y :=
      (((h.partial_x a z (mem_univ 0)).mono_of_mem_nhdsWithin (o y z)).differentiableWithinAt.hasDerivWithinAt).mono s
    have e := h.deriv (g := fun y _ => g y) p a (fun y z _ _ => d y z)
    let F := fun t => f (x+v*t) - polyWithin S (r+1) f x (v*t)
    let G := fun t => v • (g (x+v*t) - polyWithin S r g x (v*t))
    have D (t : ℝ) (z : t ∈ Icc (0:ℝ) 1) : HasDerivWithinAt F (G t) (Icc 0 1) t := by
      have b : HasDerivAt (fun u => v*u) v t := by simpa using (hasDerivAt_id' t).const_mul v
      have h₁ := (d (x+v*t) (m t z)).scomp_of_eq t (h := fun u => x+v*u)
        ((b.const_add x).hasDerivWithinAt (s := Icc (0:ℝ) 1)) (fun y h => m y h) rfl
      simpa only [F,G,smul_sub,Pi.sub_def,Function.comp_def] using!
        h₁.sub ((within_deriv S r f x (v*t)).scomp t b).hasDerivWithinAt
    have B (t : ℝ) (z : t ∈ Ico (0:ℝ) 1) :
        ‖G t‖ ≤ derivativeCost (r+1)*C * |v|^(r+1+1) := by
      have L (w : ℝ) (u : w ∈ Icc (0:ℝ) 1) : x+v*t*w ∈ I := by
        rw [mul_assoc]
        exact m _ ⟨mul_nonneg z.1 u.1,(mul_le_of_le_one_right z.1 u.2).trans z.2.le⟩
      have j := ih e (by positivity) (v*t) L
      have q : |v*t| ≤ |v| := by
        rw [abs_mul,abs_of_nonneg z.1]
        exact mul_le_of_le_one_right (abs_nonneg _) z.2.le
      have w := derivativeCost_pos r
      unfold G
      rw [norm_smul,Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left j (abs_nonneg _)).trans ?_
      rw [derivativeCost,pow_succ _ (r+1),Nat.cast_succ]
      calc
        _ ≤ |v| * (derivativeCost r * ((r+1+1:ℝ)*C) * |v|^(r+1)) := by gcongr
        _ = _ := by ring
    have q := norm_image_sub_le_of_norm_deriv_le_segment' D B 1 (right_mem_Icc.mpr zero_le_one)
    simpa only [F,mul_one,mul_zero,add_zero,within_zero,sub_self,sub_zero] using q

def polynomial (r : ℕ) (f : ℝ → E) (x h : ℝ) :=
  ∑ i ∈ Finset.range (r+1), ((i.factorial : ℝ)⁻¹ * h^i) • iteratedDeriv i f x

omit [CompleteSpace E] in
lemma poly_zero (r : ℕ) (f : ℝ → E) (x : ℝ) : polynomial r f x 0 = f x := by
  simpa only [polynomial,polyWithin,iteratedDerivWithin_univ] using within_zero univ r f x

omit [CompleteSpace E] in
lemma poly_deriv (r : ℕ) (f : ℝ → E) (x h : ℝ) :
    HasDerivAt (polynomial (r+1) f x) (polynomial r (deriv f) x h) h := by
  have e (n : ℕ) (g : ℝ → E) : polyWithin univ n g x = polynomial n g x := by
    ext y
    simp only [polyWithin,polynomial,iteratedDerivWithin_univ]
  simpa only [e,derivWithin_univ] using within_deriv univ r f x h

theorem remainder (h : RectSlopes C (r+1) I univ (fun x _ => f x)) (p : 0 ≤ C)
    (a : IsOpen I) (x v : ℝ) (m : ∀ t ∈ Icc (0:ℝ) 1, x+v*t ∈ I) :
    ‖f (x+v) - polynomial r f x v‖ ≤ derivativeCost r*C * |v|^(r+1) := by
  simpa only [polynomial,polyWithin,iteratedDerivWithin_univ] using
    within_remainder h p a.uniqueDiffOn (subset_univ I)
      (fun y z => mem_nhdsWithin_of_mem_nhds (a.mem_nhds z)) x v m

end SparseLaw.Slope.LogInsert.Nodes
