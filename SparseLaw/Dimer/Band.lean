module

public import TreeCauchy
public import TreeDegree
public import FiniteObserve
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Upper and lower messages on the tree

A finite graph is known only up to a certain depth around a vertex. Beyond that depth a message can have any
value between 0 and 1/η. The recursion turns these two values into bounds for the messages at the root:
`band true` is the upper and `band false` the lower bound. The upper bound for a message uses the lower
bounds on the near side and the upper bounds on the far side.

On a tree with at most linearly growing degrees the two bounds approach each other (`band_tendsto`), by the
contraction in the logarithm of Coste and Zhu. Hence the bounds for the probability of the pair at the root
converge to the same limit almost surely (`pairBound_tendsto`). -/
open Real Finset Filter Topology MeasureTheory
open SpectralEdge SpectralEdge.TreeSpace SpectralEdge.Star
noncomputable section
namespace SparseLaw.Dimer

variable {r η K : ℝ} {ω : TreeSpace.Ω}

/-- The upper and the lower message after n levels. -/
def band (r η : ℝ) : ℕ → Bool → TreeSpace.Ω → ℝ
  | 0, s, _ => if s then 1/η else 0
  | n+1, s, ω => msg r (branchSum η (band r η n !s) false ω) (branchSum η (band r η n s) true ω)

lemma band_meas (r η : ℝ) (n : ℕ) (s : Bool) : Measurable (band r η n s) := by
  induction n generalizing s with
  | zero => exact measurable_const
  | succ n ih =>
    have hu := branchSum_meas (ih !s) η false
    have hv := branchSum_meas (ih s) η true
    exact hv.div (measurable_const.add (hu.mul hv))

/-- The sums at a vertex are at least η. -/
lemma sum_ge {f : TreeSpace.Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) (b : Bool) : η ≤ branchSum η f b ω :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => hf _)

lemma band_bounds (hr : 0 < r) (he : 0 < η) (n : ℕ) (s : Bool) (ω : TreeSpace.Ω) :
    0 ≤ band r η n s ω ∧ band r η n s ω ≤ 1/η := by
  induction n generalizing s ω with
  | zero => cases s <;> simp [band, he.le]
  | succ n ih =>
    have hu : η ≤ branchSum η (band r η n !s) false ω := sum_ge (fun w => (ih _ w).1) _
    have hv : η ≤ branchSum η (band r η n s) true ω := sum_ge (fun w => (ih _ w).1) _
    have hp := msg_pos hr (he.trans_le hu) (he.trans_le hv)
    exact ⟨hp.le, (le_div_iff₀ he).2 ((mul_le_mul_of_nonneg_left hu hp.le).trans
      (msg_lt hr (he.trans_le hu) (he.trans_le hv)).le)⟩

lemma sum_pos (hr : 0 < r) (he : 0 < η) (n : ℕ) (s b : Bool) : 0 < branchSum η (band r η n s) b ω :=
  he.trans_le (sum_ge (fun w => (band_bounds hr he n s w).1) b)

/-- The message increases in V and decreases in U. -/
lemma msg_mono {U V U' V' : ℝ} (hr : 0 < r) (hU : 0 < U) (hV' : 0 < V') (u : U ≤ U') (v : V' ≤ V) :
    msg r U' V' ≤ msg r U V := by
  have hV := hV'.trans_le v
  have hU' := hU.trans_le u
  rw [msg, msg, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left v (sq_nonneg r), mul_le_mul_of_nonneg_left u (mul_pos hV hV').le]

lemma sum_mono {f g : TreeSpace.Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) (b : Bool) : branchSum η f b ω ≤
    branchSum η g b ω :=
  add_le_add le_rfl (sum_le_sum fun _ _ => h _)

/-- The iteration of Coste and Zhu lies between the two bounds. -/
lemma iter_mem (hr : 0 < r) (he : 0 < η) (n : ℕ) (ω : TreeSpace.Ω) :
    band r η n false ω ≤ iter r η n ω ∧ iter r η n ω ≤ band r η n true ω := by
  induction n generalizing ω with
  | zero => simp [band, iter, he.le]
  | succ n ih =>
    have p (b) : 0 < branchSum η (iter r η n) b ω :=
      he.trans_le (branchSum_lower (fun w => (iter_bounds hr he n w).1) η b ω)
    exact ⟨msg_mono hr (p _) (sum_pos hr he n _ _) (sum_mono (fun w => (ih w).2) _)
      (sum_mono (fun w => (ih w).1) _),
      msg_mono hr (sum_pos hr he n _ _) (p _) (sum_mono (fun w => (ih w).1) _)
          (sum_mono (fun w => (ih w).2) _)⟩

/-- A lower bound for the lower message at a vertex with at most D children on the near side. -/
private lemma band_lower (hr : 0 < r) (he : 0 < η) {k : ℕ} (h : GoodAt K k 0 ω) (n : ℕ) (s : Bool) :
    (band r η (n+1) s ω)⁻¹ ≤ (η + K/η + r^2/η) * ((k:ℝ)+1) := by
  have hk : (1:ℝ) ≤ (k:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  set U := branchSum η (band r η n !s) false ω
  set V := branchSum η (band r η n s) true ω
  have hv : η ≤ V := sum_ge (fun w => (band_bounds hr he n _ w).1) _
  have hu : U ≤ η + K*((k:ℝ)+1)/η := by
    refine add_le_add le_rfl ?_
    have hb := sum_le_card_nsmul (range (count false ω)) (fun i => band r η n (!s) (branch (false,i) ω)) (1/η)
      fun i _ => (band_bounds hr he n _ _).2
    rw [card_range, nsmul_eq_mul, mul_one_div] at hb
    exact hb.trans (div_le_div_of_nonneg_right (h false) he.le)
  change (msg r U V)⁻¹ ≤ _
  rw [msg, inv_div, add_div, mul_div_cancel_right₀ _ (he.trans_le hv).ne']
  have hp := div_le_div_of_nonneg_left (sq_nonneg r) he hv
  rw [mul_div_right_comm] at hu
  linarith only [hu, hp, le_mul_of_one_le_right he.le hk,
      le_mul_of_one_le_right (div_nonneg (sq_nonneg r) he.le) hk]

/-- The product of the contraction factors before level k. -/
private def shrink (η K : ℝ) (k : ℕ) := ∏ i ∈ range k, factor η K i

private lemma shrink_pos (he : 0 < η) (hK : 0 < K) (k : ℕ) : 0 < shrink η K k :=
    prod_pos fun i _ => factor_pos he hK i

/-- The distance of the bounds at level k, when the boundary is n+1 levels below. -/
private lemma band_weighted (hr : 0 < r) (he : 0 < η) (hK : 0 < K) {C : ℝ}
    (hC : C = log ((η + K/η + r^2/η)/η))
    {k n : ℕ} (h : ∀ j, GoodAt K k j ω) :
    shrink η K k * |log (band r η (n+1) true ω) - log (band r η (n+1) false ω)| ≤
      shrink η K (k+n) * (C + log (((k+n : ℕ):ℝ)+1)) := by
  have p {n s ω} : 0 < band r η (n+1) s ω := msg_pos hr (sum_pos hr he n _ _) (sum_pos hr he n _ _)
  induction n generalizing k ω with
  | zero =>
    refine mul_le_mul_of_nonneg_left ?_ (shrink_pos he hK k).le
    have one (s t : Bool) : log (band r η 1 s ω) - log (band r η 1 t ω) ≤ C + log ((k:ℝ)+1) := by
      rw [hC, ← log_div p.ne' p.ne', ← log_mul (by positivity) (by positivity)]
      refine log_le_log (div_pos p p) ?_
      rw [div_eq_mul_inv]
      refine (mul_le_mul (band_bounds hr he 1 s ω).2 (band_lower hr he (h 0) 0 t) (inv_pos.2 p).le
        (by positivity)).trans_eq (by ring)
    exact abs_sub_le_iff.2 ⟨one _ _, one _ _⟩
  | succ n ih =>
    set E := shrink η K (k+(n+1)) * (C + log (((k+(n+1) : ℕ):ℝ)+1)) with hE
    set t := E / shrink η K (k+1) with ht
    have child (b : Bool) (i : ℕ) (hi : i < count b ω) :
        |log (band r η (n+1) true (branch (b,i) ω)) - log (band r η (n+1) false (branch (b,i) ω))| ≤ t := by
      rw [ht, le_div_iff₀ (shrink_pos he hK _), mul_comm, hE, show k+(n+1) = k+1+n by omega]
      exact ih fun j => h (j+1) b i hi
    have t0 : 0 ≤ E := by
      refine mul_nonneg (shrink_pos he hK _).le
          (add_nonneg ?_ (log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))))
      rw [hC]
      refine log_nonneg ((one_le_div he).2 ?_)
      rw [add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    have sums (b : Bool) : |log (branchSum η (band r η (n+1) true) b ω) - log
        (branchSum η (band r η (n+1) false) b ω)|
        ≤ factor η K k * t :=
      sum_contract (x := fun i => band r η (n+1) true (branch (b,i) ω))
        (y := fun i => band r η (n+1) false (branch (b,i) ω)) he (div_nonneg t0 (shrink_pos he hK _).le)
            (h 0 b)
        (fun _ _ => ⟨p, (band_bounds hr he _ _ _).2⟩) (fun _ _ => ⟨p, (band_bounds hr he _ _ _).2⟩) (child b)
    have step := msg_contract hr (sum_pos hr he (n+1) false false) (sum_pos hr he (n+1) true true)
      (sum_pos hr he (n+1) true false) (sum_pos hr he (n+1) false true)
          (by rw [abs_sub_comm]; exact sums false) (sums true)
    refine (mul_le_mul_of_nonneg_left step (shrink_pos he hK k).le).trans_eq ?_
    rw [← mul_assoc, show shrink η K k * factor η K k = shrink η K (k+1) from (prod_range_succ _ _).symm]
    exact mul_div_cancel₀ _ (shrink_pos he hK _).ne'

/-- **The bounds converge to the message of the tree**, on every tree with linearly growing degrees. -/
theorem band_tendsto (hr : 0 < r) (he : 0 < η) (hK : 0 < K) (h : Good K ω) (s : Bool) :
    Tendsto (fun n => band r η n s ω) atTop (𝓝 (limit r η ω)) := by
  set C := log ((η + K/η + r^2/η)/η)
  have p {n s} : 0 < band r η (n+1) s ω := msg_pos hr (sum_pos hr he n _ _) (sum_pos hr he n _ _)
  have close : Tendsto (fun n => band r η (n+1) true ω - band r η (n+1) false ω) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => ?_) (fun n => ?_)
        (by have := (factor_limit he hK C).const_mul (1/η); rwa [mul_zero] at this)
    · exact sub_nonneg.2 ((iter_mem hr he _ ω).1.trans (iter_mem hr he _ ω).2)
    · have w := band_weighted hr he hK (k := 0) (n := n) rfl h
      rw [shrink, range_zero, prod_empty, one_mul, zero_add] at w
      -- the logarithm has slope at least η on (0, 1/η]
      have l := one_sub_inv_le_log_of_pos (div_pos (p (n := n) (s := true)) (p (n := n) (s := false)))
      rw [log_div p.ne' p.ne', inv_div] at l
      have u := (band_bounds hr he (n+1) true ω).2
      have e : band r η (n+1) true ω - band r η (n+1) false ω =
          band r η (n+1) true ω * (1 - band r η (n+1) false ω / band r η (n+1) true ω) := by
        have := (p (n := n) (s := true)).ne'
        field_simp
      rw [e]
      have a := (l.trans (le_abs_self _)).trans w
      exact (mul_le_mul_of_nonneg_left a p.le).trans (mul_le_mul_of_nonneg_right u ((abs_nonneg _).trans w))
  have it := (iter_tendsto hr he hK h).comp (tendsto_add_atTop_nat 1)
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  have lo : Tendsto (fun n => iter r η (n+1) ω - (band r η (n+1) true ω - band r η (n+1) false ω)) atTop
      (𝓝 (limit r η ω)) := by simpa using it.sub close
  have hi : Tendsto (fun n => iter r η (n+1) ω + (band r η (n+1) true ω - band r η (n+1) false ω)) atTop
      (𝓝 (limit r η ω)) := by simpa using it.add close
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi (fun n => ?_) fun n => ?_ <;>
  · have := iter_mem hr he (n+1) ω
    cases s <;> dsimp only <;> linarith

/-- The probability of the pair at the root, computed from upper or lower messages. -/
def pairBound (r η : ℝ) (n : ℕ) (s : Bool) (ω : TreeSpace.Ω) : ℝ :=
  pair r (branchSum η (band r η n !s) false ω) (branchSum η (band r η n !s) true ω)

/-- The probability of the pair at the root of the infinite tree. -/
def rootPair (r η : ℝ) (ω : TreeSpace.Ω) : ℝ :=
  pair r (branchSum η (limit r η) false ω) (branchSum η (limit r η) true ω)

lemma pairBound_meas (r η : ℝ) (n : ℕ) (s : Bool) : Measurable (pairBound r η n s) :=
  measurable_const.div (measurable_const.add
    ((branchSum_meas (band_meas r η n _) η false).mul (branchSum_meas (band_meas r η n _) η true)))

lemma rootPair_meas (r η : ℝ) : Measurable (rootPair r η) :=
  measurable_const.div (measurable_const.add
    ((branchSum_meas (limit_meas r η) η false).mul (branchSum_meas (limit_meas r η) η true)))

/-- Both bounds for the pair at the root converge to its probability, almost surely. -/
theorem pairBound_tendsto {d : ℝ} (hd : 1 < d) (hr : 0 < r) (he : 0 < η) (s : Bool) :
    ∀ᵐ ω ∂law d, Tendsto (fun n => pairBound r η n s ω) atTop (𝓝 (rootPair r η ω)) := by
  filter_upwards [good_ae hd] with ω ⟨K, hK, h⟩
  have sums (b : Bool) : Tendsto (fun n => branchSum η (band r η n !s) b ω) atTop
      (𝓝 (branchSum η (limit r η) b ω)) :=
    (tendsto_finsetSum _ fun i hi => band_tendsto hr he (by positivity : 0 < 2*K)
      (h.branch_good hK (mem_range.1 hi)) _).const_add _
  have p (b) : 0 < branchSum η (limit r η) b ω :=
    he.trans_le (branchSum_lower (fun w => (limit_bounds hr he w).1) η b ω)
  exact tendsto_const_nhds.div (((sums false).mul (sums true)).const_add _)
    (add_pos (sq_pos_of_pos hr) (mul_pos (p false) (p true))).ne'

end SparseLaw.Dimer
