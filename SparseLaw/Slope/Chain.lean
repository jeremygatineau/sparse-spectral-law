module

public import SparseLaw.MessageLaw.Distance

@[expose] public section


/-! # Extending a local discrepancy estimate along an interval -/

namespace SparseLaw.Slope
open MessageLaw Filter

/-- Bisect until each piece admits the local estimate. The number of pieces is
fixed before sending the rounding scale to zero. -/
theorem disc_chain {a b δ C : ℝ} (F : ℝ → ℕ → FiniteLaw) (hδ : 0 < δ)
    (h : ∀ᶠ n in atTop, ∀ q ∈ Set.uIcc a b, ∀ t ∈ Set.uIcc a b, |q-t| ≤ δ →
      disc (F q n) (F t n) ≤ C*(|q-t| + 1/(n:ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, disc (F a n) (F b n) ≤ C*|a-b| + ε := by
  have step (k : ℕ) (q t : ℝ) (hq : q ∈ Set.uIcc a b) (ht : t ∈ Set.uIcc a b)
      (d : |q-t| ≤ 2^k*δ) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ n in atTop, disc (F q n) (F t n) ≤ C*|q-t| + ε := by
    induction k generalizing q t ε with
    | zero =>
      simp only [pow_zero, one_mul] at d
      have lim := tendsto_one_div_atTop_nhds_zero_nat.const_mul C
      rw [mul_zero] at lim
      filter_upwards [h, lim.eventually_le_const he] with n hn en
      exact (hn q hq t ht d).trans (by rw [mul_add]; exact add_le_add le_rfl en)
    | succ k ih =>
      let m := (q+t)/2
      have hm : m ∈ Set.uIcc a b :=
        ⟨by dsimp [m]; linarith [hq.1, ht.1], by dsimp [m]; linarith [hq.2, ht.2]⟩
      have l : |q-m| = |q-t|/2 := by
        rw [show q-m = (q-t)/2 by dsimp [m]; ring, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have r : |m-t| = |q-t|/2 := by
        rw [show m-t = (q-t)/2 by dsimp [m]; ring, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      rw [pow_succ] at d
      filter_upwards [ih q m hq hm (by rw [l]; linarith) _ (half_pos he),
        ih m t hm ht (by rw [r]; linarith) _ (half_pos he)] with n hn hn'
      refine (disc_triangle _ (F m n) _).trans ((add_le_add hn hn').trans ?_)
      rw [l, r]
      exact le_of_eq (by ring)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (|a-b|/δ) (by norm_num : (1:ℝ) < 2)
  exact step k a b Set.left_mem_uIcc Set.right_mem_uIcc ((div_lt_iff₀ hδ).mp hk).le

end SparseLaw.Slope
