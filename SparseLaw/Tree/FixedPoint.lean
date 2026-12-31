module

public import SparseLaw.Tree.ChildSum
public import SparseLaw.Tree.PoissonLaw

@[expose] public section


/-! The stationary equation of the message-passing recursion,

  X = V / (q + U V),   V = η + d⁻¹ Σ X over the V-children,   U = η + d⁻¹ Σ X over the U-children.

`Fixed` states it for the law of X: the inputs U and V are independent Poisson mixtures and the
output has the law of the children. `step` states it pathwise, on any environment of finite
branching, which need not be random or acyclic. For η > 0 the update is increasing in the
V-children and decreasing in the U-children. The iterates started from the bounds 0 and 1/η are
therefore nested, and `limits` gives their two limits. These solve a crossed pair of equations.
`Tree/Existence` shows that on the Poisson tree the two limits agree. -/
open Filter Topology MeasureTheory
open scoped NNReal
noncomputable section
namespace SparseLaw.Stationary
open PoissonLaw

variable (d : ℝ≥0) (q η : ℝ)

/-- The update as a function of the pair of inputs z = (U, V). -/
def message (q : ℝ) (z : ℝ × ℝ) := z.2 / (q + z.1 * z.2)

lemma measurable_message : Measurable (message q) := by unfold message; fun_prop

/-- Fixed point on nonnegative probability laws. The bound X ≤ 1/η follows from the update. -/
structure Fixed (ν : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  nonneg : ∀ᵐ x ∂ν, 0 ≤ x
  equation : (inputPair d η ⟨ν, prob⟩).map (message q) = ν

namespace Tree

variable {Ω : Type} (T : LogRatio.Tree Ω) (d q η : ℝ)

/-- The input η + d⁻¹ Σ x over the children on one side: V for `true`, U for `false`. -/
def branchInput (s : Bool) (x : Ω → ℝ) (w : Ω) :=
  η + T.avg d w s x

/-- One update, with the messages x on the V-children and y on the U-children. -/
def step (x y : Ω → ℝ) (w : Ω) :=
  message q (branchInput T d η false y w, branchInput T d η true x w)

/-- The extremal iterates. They start from the upper bound 1/η for `true` and from 0 for `false`.
The U-side enters with the opposite sign, so each iterate uses the other one there. -/
def iter : ℕ → Bool → Ω → ℝ
  | 0, s, _ => if s then 1 / η else 0
  | n+1, s, w => step T d q η (iter n s) (iter n (!s)) w

variable {T d q η} (hd : 0 < d) (hq : 0 < q) (he : 0 < η)
include hd in
lemma branchInput_mono {x y : Ω → ℝ} (h : x ≤ y) (s : Bool) (w : Ω) :
    branchInput T d η s x w ≤ branchInput T d η s y w :=
  add_le_add_right (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h (T.child w s i)) hd.le) _

include hd in
lemma le_branchInput {x : Ω → ℝ} (h : 0 ≤ x) (s : Bool) (w : Ω) : η ≤ branchInput T d η s x w :=
  le_add_of_nonneg_right (T.nonneg hd w s h)

include hd hq he in
/-- One update of nonnegative messages lies in [0, 1/η]. -/
lemma step_bounds {x y : Ω → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ step T d q η x y ∧ step T d q η x y ≤ fun _ => 1 / η := by
  have aux (w : Ω) : 0 ≤ step T d q η x y w ∧ step T d q η x y w ≤ 1 / η := by
    have ha := le_branchInput (T := T) (η := η) hd hy false w
    have hb := he.trans_le (le_branchInput (T := T) hd hx true w)
    have hp := he.trans_le ha
    simp only [step, message]
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) he, one_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_right ha hb.le).trans (le_add_of_nonneg_left hq.le)
  exact ⟨fun w => (aux w).1, fun w => (aux w).2⟩

include hd hq he in
/-- The update increases with the V-messages and decreases with the U-messages. -/
lemma step_mono {x y u v : Ω → ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) (h : x ≤ u) (g : v ≤ y) :
    step T d q η x y ≤ step T d q η u v := by
  intro w
  have a := branchInput_mono (T := T) (η := η) hd g false w
  have b := branchInput_mono (T := T) (η := η) hd h true w
  have c := he.trans_le (le_branchInput (T := T) hd hv false w)
  have e := he.trans_le (le_branchInput (T := T) hd hx true w)
  have f := c.trans_le a
  have j := e.trans_le b
  simp only [step, message]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right a (mul_pos e j).le, mul_le_mul_of_nonneg_left b hq.le]

local notation "I" => iter T d q η
include hd hq he in
/-- All iterates lie in [0, 1/η]. -/
lemma iter_bounds (n : ℕ) (s : Bool) : 0 ≤ I n s ∧ I n s ≤ fun _ => 1 / η := by
  induction n generalizing s with
  | zero => cases s <;> constructor <;> intro w <;> simp [iter, he.le]
  | succ n ih => exact step_bounds hd hq he (ih s).1 (ih (!s)).1

include hd hq he in
/-- The lower iterates increase, the upper ones decrease, and they stay ordered. -/
lemma nested (n : ℕ) :
    I n false ≤ I (n+1) false ∧ I (n+1) false ≤ I (n+1) true ∧ I (n+1) true ≤ I n true := by
  have p := iter_bounds (T := T) hd hq he
  induction n with
  | zero =>
    have h : I 0 false ≤ I 0 true := (p 0 true).1
    exact ⟨(p 1 false).1, step_mono hd hq he (p 0 false).1 (p 0 false).1 h h, (p 1 true).2⟩
  | succ n ih =>
    exact ⟨step_mono hd hq he (p n false).1 (p (n+1) true).1 ih.1 ih.2.2,
      step_mono hd hq he (p (n+1) false).1 (p (n+1) false).1 ih.2.1 ih.2.1,
      step_mono hd hq he (p (n+1) true).1 (p n false).1 ih.2.2 ih.1⟩

/-- Inputs are continuous under pointwise convergence. -/
lemma branchInput_lim {x : ℕ → Ω → ℝ} {y : Ω → ℝ}
    (h : ∀ w, Tendsto (fun n => x n w) atTop (𝓝 (y w))) (s : Bool) (w : Ω) :
    Tendsto (fun n => branchInput T d η s (x n) w) atTop (𝓝 (branchInput T d η s y w)) :=
  tendsto_const_nhds.add ((tendsto_finsetSum _ fun i _ => h (T.child w s i)).div_const d)

include hd hq he in
/-- The extremal iterates converge at every vertex. Their limits are ordered, bounded, and solve
the crossed equations. -/
theorem limits :
    ∃ x : Bool → Ω → ℝ, x false ≤ x true ∧
      ∀ s, (∀ w, Tendsto (fun n => I n s w) atTop (𝓝 (x s w))) ∧
        0 ≤ x s ∧ x s ≤ (fun _ => 1 / η) ∧ x s = step T d q η (x s) (x (!s)) := by
  have p := iter_bounds (T := T) hd hq he
  have r := nested (T := T) hd hq he
  have ex (s : Bool) (w : Ω) : ∃ z, Tendsto (fun n => I n s w) atTop (𝓝 z) := by
    cases s
    · exact ⟨_, tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => (r n).1 w)
        ⟨1 / η, Set.forall_mem_range.mpr fun n => (p n false).2 w⟩⟩
    · exact ⟨_, tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => (r n).2.2 w)
        ⟨0, Set.forall_mem_range.mpr fun n => (p n true).1 w⟩⟩
  choose x hx using ex
  have pos (s) : 0 ≤ x s := fun w => ge_of_tendsto (hx s w) (.of_forall fun n => (p n s).1 w)
  have ordered : x false ≤ x true := fun w =>
    le_of_tendsto_of_tendsto ((hx false w).comp (tendsto_add_atTop_nat 1))
      ((hx true w).comp (tendsto_add_atTop_nat 1)) (.of_forall fun n => (r n).2.1 w)
  refine ⟨x, ordered, fun s => ⟨hx s, pos s,
    fun w => le_of_tendsto (hx s w) (.of_forall fun n => (p n s).2 w), funext fun w => ?_⟩⟩
  have a := branchInput_lim (T := T) (d := d) (η := η) (x := fun n => I n (!s)) (hx (!s)) false w
  have b := branchInput_lim (T := T) (d := d) (η := η) (x := fun n => I n s) (hx s) true w
  have u := he.trans_le (le_branchInput (T := T) hd (pos (!s)) false w)
  have v := he.trans_le (le_branchInput (T := T) hd (pos s) true w)
  exact tendsto_nhds_unique ((hx s w).comp (tendsto_add_atTop_nat 1))
    (b.div (tendsto_const_nhds.add (a.mul b)) (add_pos hq (mul_pos u v)).ne')

end Tree
end SparseLaw.Stationary
